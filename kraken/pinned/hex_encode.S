
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

000000000000172b <hex_encode>:
    172b:	48 85 f6             	test   %rsi,%rsi
    172e:	74 37                	je     1767 <hex_encode+0x3c>
    1730:	b8 00 00 00 00       	mov    $0x0,%eax
    1735:	4c 8d 05 b4 5d 00 00 	lea    0x5db4(%rip),%r8        # 74f0 <H.0>
    173c:	0f b6 0c 07          	movzbl (%rdi,%rax,1),%ecx
    1740:	c0 e9 04             	shr    $0x4,%cl
    1743:	83 e1 0f             	and    $0xf,%ecx
    1746:	41 0f b6 0c 08       	movzbl (%r8,%rcx,1),%ecx
    174b:	88 0c 42             	mov    %cl,(%rdx,%rax,2)
    174e:	0f b6 0c 07          	movzbl (%rdi,%rax,1),%ecx
    1752:	83 e1 0f             	and    $0xf,%ecx
    1755:	41 0f b6 0c 08       	movzbl (%r8,%rcx,1),%ecx
    175a:	88 4c 42 01          	mov    %cl,0x1(%rdx,%rax,2)
    175e:	48 83 c0 01          	add    $0x1,%rax
    1762:	48 39 c6             	cmp    %rax,%rsi
    1765:	75 d5                	jne    173c <hex_encode+0x11>
    1767:	c6 04 72 00          	movb   $0x0,(%rdx,%rsi,2)
    176b:	c3                   	ret

Disassembly of section .fini:
