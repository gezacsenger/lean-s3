
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000002683 <curl_pool_key_init>:
    2683:	48 83 ec 08          	sub    $0x8,%rsp
    2687:	48 8d 35 7f 03 00 00 	lea    0x37f(%rip),%rsi        # 2a0d <curl_pool_destroy>
    268e:	48 8d 3d 7f 6a 00 00 	lea    0x6a7f(%rip),%rdi        # 9114 <g_pool_key>
    2695:	e8 36 ea ff ff       	call   10d0 <pthread_key_create@plt>
    269a:	85 c0                	test   %eax,%eax
    269c:	0f 94 c0             	sete   %al
    269f:	0f b6 c0             	movzbl %al,%eax
    26a2:	89 05 68 6a 00 00    	mov    %eax,0x6a68(%rip)        # 9110 <g_pool_key_ok>
    26a8:	48 83 c4 08          	add    $0x8,%rsp
    26ac:	c3                   	ret

Disassembly of section .fini:
