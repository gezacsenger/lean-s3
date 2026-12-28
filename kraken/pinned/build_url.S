
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

000000000000156b <build_url>:
    156b:	41 55                	push   %r13
    156d:	41 54                	push   %r12
    156f:	55                   	push   %rbp
    1570:	53                   	push   %rbx
    1571:	48 81 ec 28 20 00 00 	sub    $0x2028,%rsp
    1578:	49 89 fd             	mov    %rdi,%r13
    157b:	48 89 f5             	mov    %rsi,%rbp
    157e:	48 89 d3             	mov    %rdx,%rbx
    1581:	49 89 cc             	mov    %rcx,%r12
    1584:	48 c7 84 24 18 20 00 	movq   $0x0,0x2018(%rsp)
    158b:	00 00 00 00 00 
    1590:	48 c7 44 24 08 00 00 	movq   $0x0,0x8(%rsp)
    1597:	00 00 
    1599:	48 89 f7             	mov    %rsi,%rdi
    159c:	e8 ff fa ff ff       	call   10a0 <strlen@plt>
    15a1:	48 89 c6             	mov    %rax,%rsi
    15a4:	48 8d 54 24 10       	lea    0x10(%rsp),%rdx
    15a9:	4c 8d 44 24 08       	lea    0x8(%rsp),%r8
    15ae:	b9 ff 1f 00 00       	mov    $0x1fff,%ecx
    15b3:	48 89 ef             	mov    %rbp,%rdi
    15b6:	e8 80 00 00 00       	call   163b <pure_uri_encode_path>
    15bb:	85 c0                	test   %eax,%eax
    15bd:	75 75                	jne    1634 <build_url+0xc9>
    15bf:	4d 85 e4             	test   %r12,%r12
    15c2:	74 07                	je     15cb <build_url+0x60>
    15c4:	41 80 3c 24 00       	cmpb   $0x0,(%r12)
    15c9:	75 48                	jne    1613 <build_url+0xa8>
    15cb:	48 85 db             	test   %rbx,%rbx
    15ce:	48 8d 05 70 5a 00 00 	lea    0x5a70(%rip),%rax        # 7045 <_fini+0xfb9>
    15d5:	48 0f 44 d8          	cmove  %rax,%rbx
    15d9:	48 8d bc 24 18 20 00 	lea    0x2018(%rsp),%rdi
    15e0:	00 
    15e1:	4c 8d 44 24 10       	lea    0x10(%rsp),%r8
    15e6:	48 89 d9             	mov    %rbx,%rcx
    15e9:	4c 89 ea             	mov    %r13,%rdx
    15ec:	48 8d 35 3d 5c 00 00 	lea    0x5c3d(%rip),%rsi        # 7230 <_fini+0x11a4>
    15f3:	b8 00 00 00 00       	mov    $0x0,%eax
    15f8:	e8 93 fb ff ff       	call   1190 <asprintf@plt>
    15fd:	48 8b 84 24 18 20 00 	mov    0x2018(%rsp),%rax
    1604:	00 
    1605:	48 81 c4 28 20 00 00 	add    $0x2028,%rsp
    160c:	5b                   	pop    %rbx
    160d:	5d                   	pop    %rbp
    160e:	41 5c                	pop    %r12
    1610:	41 5d                	pop    %r13
    1612:	c3                   	ret
    1613:	48 8d bc 24 18 20 00 	lea    0x2018(%rsp),%rdi
    161a:	00 
    161b:	4c 8d 44 24 10       	lea    0x10(%rsp),%r8
    1620:	4c 89 e9             	mov    %r13,%rcx
    1623:	4c 89 e2             	mov    %r12,%rdx
    1626:	48 8d 35 22 5a 00 00 	lea    0x5a22(%rip),%rsi        # 704f <_fini+0xfc3>
    162d:	e8 5e fb ff ff       	call   1190 <asprintf@plt>
    1632:	eb c9                	jmp    15fd <build_url+0x92>
    1634:	b8 00 00 00 00       	mov    $0x0,%eax
    1639:	eb ca                	jmp    1605 <build_url+0x9a>

Disassembly of section .fini:
