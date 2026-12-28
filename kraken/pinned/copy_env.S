
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

00000000000026ad <copy_env>:
    26ad:	41 54                	push   %r12
    26af:	55                   	push   %rbp
    26b0:	53                   	push   %rbx
    26b1:	49 89 fc             	mov    %rdi,%r12
    26b4:	48 89 f5             	mov    %rsi,%rbp
    26b7:	48 89 d7             	mov    %rdx,%rdi
    26ba:	e8 71 e9 ff ff       	call   1030 <getenv@plt>
    26bf:	48 89 c3             	mov    %rax,%rbx
    26c2:	48 85 c0             	test   %rax,%rax
    26c5:	48 8d 05 cc 4a 00 00 	lea    0x4acc(%rip),%rax        # 7198 <_fini+0x110c>
    26cc:	48 0f 44 d8          	cmove  %rax,%rbx
    26d0:	48 89 df             	mov    %rbx,%rdi
    26d3:	e8 c8 e9 ff ff       	call   10a0 <strlen@plt>
    26d8:	48 39 e8             	cmp    %rbp,%rax
    26db:	73 19                	jae    26f6 <copy_env+0x49>
    26dd:	48 8d 50 01          	lea    0x1(%rax),%rdx
    26e1:	48 89 de             	mov    %rbx,%rsi
    26e4:	4c 89 e7             	mov    %r12,%rdi
    26e7:	e8 44 ea ff ff       	call   1130 <memcpy@plt>
    26ec:	b8 00 00 00 00       	mov    $0x0,%eax
    26f1:	5b                   	pop    %rbx
    26f2:	5d                   	pop    %rbp
    26f3:	41 5c                	pop    %r12
    26f5:	c3                   	ret
    26f6:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    26fb:	eb f4                	jmp    26f1 <copy_env+0x44>

Disassembly of section .fini:
