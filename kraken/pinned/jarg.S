
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000001fe8 <jarg>:
    1fe8:	55                   	push   %rbp
    1fe9:	53                   	push   %rbx
    1fea:	48 83 ec 08          	sub    $0x8,%rsp
    1fee:	48 89 fd             	mov    %rdi,%rbp
    1ff1:	48 89 f3             	mov    %rsi,%rbx
    1ff4:	48 85 f6             	test   %rsi,%rsi
    1ff7:	74 12                	je     200b <jarg+0x23>
    1ff9:	48 89 de             	mov    %rbx,%rsi
    1ffc:	48 89 ef             	mov    %rbp,%rdi
    1fff:	e8 2c ff ff ff       	call   1f30 <jstr>
    2004:	48 83 c4 08          	add    $0x8,%rsp
    2008:	5b                   	pop    %rbx
    2009:	5d                   	pop    %rbp
    200a:	c3                   	ret
    200b:	48 8b 07             	mov    (%rdi),%rax
    200e:	ff 90 20 07 00 00    	call   *0x720(%rax)
    2014:	84 c0                	test   %al,%al
    2016:	75 e1                	jne    1ff9 <jarg+0x11>
    2018:	48 8d 35 0c 50 00 00 	lea    0x500c(%rip),%rsi        # 702b <_fini+0xf9f>
    201f:	48 89 ef             	mov    %rbp,%rdi
    2022:	e8 d5 fe ff ff       	call   1efc <jthrow>
    2027:	eb d0                	jmp    1ff9 <jarg+0x11>

Disassembly of section .fini:
