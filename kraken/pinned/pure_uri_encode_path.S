
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

000000000000163b <pure_uri_encode_path>:
    163b:	49 89 d1             	mov    %rdx,%r9
    163e:	49 89 ca             	mov    %rcx,%r10
    1641:	48 85 f6             	test   %rsi,%rsi
    1644:	0f 84 c5 00 00 00    	je     170f <pure_uri_encode_path+0xd4>
    164a:	55                   	push   %rbp
    164b:	53                   	push   %rbx
    164c:	48 89 fa             	mov    %rdi,%rdx
    164f:	48 01 f7             	add    %rsi,%rdi
    1652:	be 00 00 00 00       	mov    $0x0,%esi
    1657:	48 8d 1d b2 5e 00 00 	lea    0x5eb2(%rip),%rbx        # 7510 <H.1>
    165e:	49 bb ff ff ff 43 ff 	movabs $0x23ffffff43ffffff,%r11
    1665:	ff ff 23 
    1668:	eb 5a                	jmp    16c4 <pure_uri_encode_path+0x89>
    166a:	3c 2c                	cmp    $0x2c,%al
    166c:	77 3d                	ja     16ab <pure_uri_encode_path+0x70>
    166e:	48 8d 6e 03          	lea    0x3(%rsi),%rbp
    1672:	4c 39 d5             	cmp    %r10,%rbp
    1675:	0f 83 86 00 00 00    	jae    1701 <pure_uri_encode_path+0xc6>
    167b:	41 c6 04 31 25       	movb   $0x25,(%r9,%rsi,1)
    1680:	89 c1                	mov    %eax,%ecx
    1682:	c0 e9 04             	shr    $0x4,%cl
    1685:	83 e1 0f             	and    $0xf,%ecx
    1688:	0f b6 0c 0b          	movzbl (%rbx,%rcx,1),%ecx
    168c:	41 88 4c 31 01       	mov    %cl,0x1(%r9,%rsi,1)
    1691:	83 e0 0f             	and    $0xf,%eax
    1694:	0f b6 04 03          	movzbl (%rbx,%rax,1),%eax
    1698:	41 88 44 31 02       	mov    %al,0x2(%r9,%rsi,1)
    169d:	48 89 ee             	mov    %rbp,%rsi
    16a0:	eb 19                	jmp    16bb <pure_uri_encode_path+0x80>
    16a2:	8d 48 bf             	lea    -0x41(%rax),%ecx
    16a5:	49 0f a3 cb          	bt     %rcx,%r11
    16a9:	73 c3                	jae    166e <pure_uri_encode_path+0x33>
    16ab:	48 8d 4e 01          	lea    0x1(%rsi),%rcx
    16af:	4c 39 d1             	cmp    %r10,%rcx
    16b2:	73 46                	jae    16fa <pure_uri_encode_path+0xbf>
    16b4:	41 88 04 31          	mov    %al,(%r9,%rsi,1)
    16b8:	48 89 ce             	mov    %rcx,%rsi
    16bb:	48 83 c2 01          	add    $0x1,%rdx
    16bf:	48 39 fa             	cmp    %rdi,%rdx
    16c2:	74 1d                	je     16e1 <pure_uri_encode_path+0xa6>
    16c4:	0f b6 02             	movzbl (%rdx),%eax
    16c7:	3c 7e                	cmp    $0x7e,%al
    16c9:	77 10                	ja     16db <pure_uri_encode_path+0xa0>
    16cb:	3c 40                	cmp    $0x40,%al
    16cd:	77 d3                	ja     16a2 <pure_uri_encode_path+0x67>
    16cf:	3c 2e                	cmp    $0x2e,%al
    16d1:	76 97                	jbe    166a <pure_uri_encode_path+0x2f>
    16d3:	8d 48 d0             	lea    -0x30(%rax),%ecx
    16d6:	80 f9 09             	cmp    $0x9,%cl
    16d9:	76 d0                	jbe    16ab <pure_uri_encode_path+0x70>
    16db:	3c 2f                	cmp    $0x2f,%al
    16dd:	75 8f                	jne    166e <pure_uri_encode_path+0x33>
    16df:	eb ca                	jmp    16ab <pure_uri_encode_path+0x70>
    16e1:	48 8d 46 01          	lea    0x1(%rsi),%rax
    16e5:	4c 39 d0             	cmp    %r10,%rax
    16e8:	77 1e                	ja     1708 <pure_uri_encode_path+0xcd>
    16ea:	41 c6 04 31 00       	movb   $0x0,(%r9,%rsi,1)
    16ef:	49 89 30             	mov    %rsi,(%r8)
    16f2:	b8 00 00 00 00       	mov    $0x0,%eax
    16f7:	5b                   	pop    %rbx
    16f8:	5d                   	pop    %rbp
    16f9:	c3                   	ret
    16fa:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    16ff:	eb f6                	jmp    16f7 <pure_uri_encode_path+0xbc>
    1701:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    1706:	eb ef                	jmp    16f7 <pure_uri_encode_path+0xbc>
    1708:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    170d:	eb e8                	jmp    16f7 <pure_uri_encode_path+0xbc>
    170f:	48 8d 46 01          	lea    0x1(%rsi),%rax
    1713:	48 39 c8             	cmp    %rcx,%rax
    1716:	77 0d                	ja     1725 <pure_uri_encode_path+0xea>
    1718:	c6 04 32 00          	movb   $0x0,(%rdx,%rsi,1)
    171c:	49 89 30             	mov    %rsi,(%r8)
    171f:	b8 00 00 00 00       	mov    $0x0,%eax
    1724:	c3                   	ret
    1725:	b8 ff ff ff ff       	mov    $0xffffffff,%eax
    172a:	c3                   	ret

Disassembly of section .fini:
