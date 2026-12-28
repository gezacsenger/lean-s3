
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

00000000000026fd <load_creds>:
    26fd:	53                   	push   %rbx
    26fe:	48 89 fb             	mov    %rdi,%rbx
    2701:	48 8d 15 6b 49 00 00 	lea    0x496b(%rip),%rdx        # 7073 <_fini+0xfe7>
    2708:	be 80 00 00 00       	mov    $0x80,%esi
    270d:	e8 9b ff ff ff       	call   26ad <copy_env>
    2712:	89 c2                	mov    %eax,%edx
    2714:	48 8d 05 3d 4b 00 00 	lea    0x4b3d(%rip),%rax        # 7258 <_fini+0x11cc>
    271b:	85 d2                	test   %edx,%edx
    271d:	74 02                	je     2721 <load_creds+0x24>
    271f:	5b                   	pop    %rbx
    2720:	c3                   	ret
    2721:	48 8d bb 80 00 00 00 	lea    0x80(%rbx),%rdi
    2728:	48 8d 15 56 49 00 00 	lea    0x4956(%rip),%rdx        # 7085 <_fini+0xff9>
    272f:	be 80 00 00 00       	mov    $0x80,%esi
    2734:	e8 74 ff ff ff       	call   26ad <copy_env>
    2739:	89 c2                	mov    %eax,%edx
    273b:	48 8d 05 16 4b 00 00 	lea    0x4b16(%rip),%rax        # 7258 <_fini+0x11cc>
    2742:	85 d2                	test   %edx,%edx
    2744:	75 d9                	jne    271f <load_creds+0x22>
    2746:	48 8d bb 00 01 00 00 	lea    0x100(%rbx),%rdi
    274d:	48 8d 15 47 49 00 00 	lea    0x4947(%rip),%rdx        # 709b <_fini+0x100f>
    2754:	be 00 14 00 00       	mov    $0x1400,%esi
    2759:	e8 4f ff ff ff       	call   26ad <copy_env>
    275e:	89 c2                	mov    %eax,%edx
    2760:	48 8d 05 f1 4a 00 00 	lea    0x4af1(%rip),%rax        # 7258 <_fini+0x11cc>
    2767:	85 d2                	test   %edx,%edx
    2769:	75 b4                	jne    271f <load_creds+0x22>
    276b:	80 bb 00 01 00 00 00 	cmpb   $0x0,0x100(%rbx)
    2772:	0f 95 c0             	setne  %al
    2775:	0f b6 c0             	movzbl %al,%eax
    2778:	89 83 00 15 00 00    	mov    %eax,0x1500(%rbx)
    277e:	48 8d 05 3b 4d 00 00 	lea    0x4d3b(%rip),%rax        # 74c0 <NO_CREDS>
    2785:	80 3b 00             	cmpb   $0x0,(%rbx)
    2788:	74 95                	je     271f <load_creds+0x22>
    278a:	80 bb 80 00 00 00 00 	cmpb   $0x0,0x80(%rbx)
    2791:	ba 00 00 00 00       	mov    $0x0,%edx
    2796:	48 0f 45 c2          	cmovne %rdx,%rax
    279a:	eb 83                	jmp    271f <load_creds+0x22>

Disassembly of section .fini:
