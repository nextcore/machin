package main

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestMachwebKeepAlive(t *testing.T) {
	mw, err := os.ReadFile("framework/machweb.src")
	if err != nil {
		t.Skip("framework/machweb.src not found")
	}
	port := freeLoopbackPort(t)
	app := fmt.Sprintf(`
func handle(req) (res) {
    res = Response{status: "200 OK", ctype: "text/plain", body: "hello:" + req.path}
}
func main() {
    serve_on("127.0.0.1", %d, func(req) { return handle(req) })
}
`, port)
	prog, perr := progFromSrcErr(string(mw) + app)
	if perr != nil {
		t.Fatalf("parse: %v", perr)
	}
	bin := filepath.Join(t.TempDir(), "ka_server")
	if err := BuildBinary(prog, bin, false); err != nil {
		t.Fatalf("build: %v", err)
	}
	cmd := exec.Command(bin)
	if err := cmd.Start(); err != nil {
		t.Fatalf("start: %v", err)
	}
	t.Cleanup(func() { cmd.Process.Kill(); cmd.Wait() })

	addr := fmt.Sprintf("127.0.0.1:%d", port)
	var conn net.Conn
	for i := 0; i < 200; i++ {
		if c, err := net.Dial("tcp", addr); err == nil {
			conn = c
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if conn == nil {
		t.Fatalf("server did not listen on %s", addr)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(5 * time.Second))
	br := bufio.NewReader(conn)

	// 1st and 2nd requests: HTTP/1.1 keep-alive on the same TCP connection
	for _, path := range []string{"/first", "/second"} {
		fmt.Fprintf(conn, "GET %s HTTP/1.1\r\nHost: localhost\r\n\r\n", path)
		resp, err := http.ReadResponse(br, nil)
		if err != nil {
			t.Fatalf("ReadResponse(%s): %v", path, err)
		}
		body, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		if got := string(body); got != "hello:"+path {
			t.Fatalf("%s: got body %q, want %q", path, got, "hello:"+path)
		}
		if got := strings.ToLower(resp.Header.Get("Connection")); got != "keep-alive" {
			t.Fatalf("%s: got Connection %q, want keep-alive", path, got)
		}
	}

	// 3rd request: explicit Connection: close
	fmt.Fprintf(conn, "GET /third HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
	resp, err := http.ReadResponse(br, nil)
	if err != nil {
		t.Fatalf("ReadResponse(/third): %v", err)
	}
	body, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	if got := string(body); got != "hello:/third" {
		t.Fatalf("/third: got body %q, want %q", got, "hello:/third")
	}
	if !resp.Close {
		t.Fatalf("/third: expected resp.Close=true (Connection: close), got false (Connection=%q)", resp.Header.Get("Connection"))
	}

	// Server should have closed the connection; next read should hit EOF
	buf := make([]byte, 1)
	if n, err := br.Read(buf); n != 0 || err != io.EOF {
		t.Fatalf("expected EOF after Connection: close, got n=%d err=%v", n, err)
	}
}
