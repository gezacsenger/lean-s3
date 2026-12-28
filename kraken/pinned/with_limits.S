
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000002621 <with_limits>:
    2621:	53                   	push   %rbx
    2622:	48 89 fb             	mov    %rdi,%rbx
    2625:	ba 01 00 00 00       	mov    $0x1,%edx
    262a:	be 63 00 00 00       	mov    $0x63,%esi
    262f:	b8 00 00 00 00       	mov    $0x0,%eax
    2634:	e8 97 eb ff ff       	call   11d0 <curl_easy_setopt@plt>
    2639:	ba 0a 00 00 00       	mov    $0xa,%edx
    263e:	be 4e 00 00 00       	mov    $0x4e,%esi
    2643:	48 89 df             	mov    %rbx,%rdi
    2646:	b8 00 00 00 00       	mov    $0x0,%eax
    264b:	e8 80 eb ff ff       	call   11d0 <curl_easy_setopt@plt>
    2650:	ba 01 00 00 00       	mov    $0x1,%edx
    2655:	be 13 00 00 00       	mov    $0x13,%esi
    265a:	48 89 df             	mov    %rbx,%rdi
    265d:	b8 00 00 00 00       	mov    $0x0,%eax
    2662:	e8 69 eb ff ff       	call   11d0 <curl_easy_setopt@plt>
    2667:	ba 1e 00 00 00       	mov    $0x1e,%edx
    266c:	be 14 00 00 00       	mov    $0x14,%esi
    2671:	48 89 df             	mov    %rbx,%rdi
    2674:	b8 00 00 00 00       	mov    $0x0,%eax
    2679:	e8 52 eb ff ff       	call   11d0 <curl_easy_setopt@plt>
    267e:	48 89 d8             	mov    %rbx,%rax
    2681:	5b                   	pop    %rbx
    2682:	c3                   	ret

Disassembly of section .fini:
