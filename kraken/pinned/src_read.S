
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

000000000000242d <src_read>:
    242d:	55                   	push   %rbp
    242e:	53                   	push   %rbx
    242f:	48 83 ec 08          	sub    $0x8,%rsp
    2433:	48 89 cd             	mov    %rcx,%rbp
    2436:	48 8b 41 10          	mov    0x10(%rcx),%rax
    243a:	48 8b 59 08          	mov    0x8(%rcx),%rbx
    243e:	48 29 c3             	sub    %rax,%rbx
    2441:	48 0f af f2          	imul   %rdx,%rsi
    2445:	48 39 f3             	cmp    %rsi,%rbx
    2448:	48 0f 47 de          	cmova  %rsi,%rbx
    244c:	48 03 01             	add    (%rcx),%rax
    244f:	48 89 c6             	mov    %rax,%rsi
    2452:	48 89 da             	mov    %rbx,%rdx
    2455:	e8 d6 ec ff ff       	call   1130 <memcpy@plt>
    245a:	48 01 5d 10          	add    %rbx,0x10(%rbp)
    245e:	48 89 d8             	mov    %rbx,%rax
    2461:	48 83 c4 08          	add    $0x8,%rsp
    2465:	5b                   	pop    %rbx
    2466:	5d                   	pop    %rbp
    2467:	c3                   	ret

Disassembly of section .fini:
