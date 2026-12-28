
/w/target/pin/liblean_s3.so:     file format elf64-x86-64


Disassembly of section .init:

Disassembly of section .plt:

Disassembly of section .text:

0000000000002468 <curl_pool_acquire>:
    2468:	41 56                	push   %r14
    246a:	41 55                	push   %r13
    246c:	41 54                	push   %r12
    246e:	55                   	push   %rbp
    246f:	53                   	push   %rbx
    2470:	49 89 fc             	mov    %rdi,%r12
    2473:	48 8d 35 09 02 00 00 	lea    0x209(%rip),%rsi        # 2683 <curl_pool_key_init>
    247a:	48 8d 3d 8b 6c 00 00 	lea    0x6c8b(%rip),%rdi        # 910c <g_pool_once>
    2481:	e8 7a ed ff ff       	call   1200 <pthread_once@plt>
    2486:	bb 00 00 00 00       	mov    $0x0,%ebx
    248b:	83 3d 7e 6c 00 00 00 	cmpl   $0x0,0x6c7e(%rip)        # 9110 <g_pool_key_ok>
    2492:	0f 84 22 01 00 00    	je     25ba <curl_pool_acquire+0x152>
    2498:	8b 3d 76 6c 00 00    	mov    0x6c76(%rip),%edi        # 9114 <g_pool_key>
    249e:	e8 dd eb ff ff       	call   1080 <pthread_getspecific@plt>
    24a3:	49 89 c5             	mov    %rax,%r13
    24a6:	48 85 c0             	test   %rax,%rax
    24a9:	0f 84 a7 00 00 00    	je     2556 <curl_pool_acquire+0xee>
    24af:	45 8b b5 40 08 00 00 	mov    0x840(%r13),%r14d
    24b6:	45 85 f6             	test   %r14d,%r14d
    24b9:	7e 2a                	jle    24e5 <curl_pool_acquire+0x7d>
    24bb:	4c 89 ed             	mov    %r13,%rbp
    24be:	bb 00 00 00 00       	mov    $0x0,%ebx
    24c3:	4c 89 e6             	mov    %r12,%rsi
    24c6:	48 89 ef             	mov    %rbp,%rdi
    24c9:	e8 22 ec ff ff       	call   10f0 <strcmp@plt>
    24ce:	85 c0                	test   %eax,%eax
    24d0:	0f 84 bc 00 00 00    	je     2592 <curl_pool_acquire+0x12a>
    24d6:	83 c3 01             	add    $0x1,%ebx
    24d9:	48 81 c5 08 01 00 00 	add    $0x108,%rbp
    24e0:	44 39 f3             	cmp    %r14d,%ebx
    24e3:	75 de                	jne    24c3 <curl_pool_acquire+0x5b>
    24e5:	e8 86 ec ff ff       	call   1170 <curl_easy_init@plt>
    24ea:	48 89 c3             	mov    %rax,%rbx
    24ed:	48 85 c0             	test   %rax,%rax
    24f0:	0f 84 c4 00 00 00    	je     25ba <curl_pool_acquire+0x152>
    24f6:	41 8b 85 40 08 00 00 	mov    0x840(%r13),%eax
    24fd:	83 f8 07             	cmp    $0x7,%eax
    2500:	0f 8e c0 00 00 00    	jle    25c6 <curl_pool_acquire+0x15e>
    2506:	49 8b bd 00 01 00 00 	mov    0x100(%r13),%rdi
    250d:	e8 ce ec ff ff       	call   11e0 <curl_easy_cleanup@plt>
    2512:	49 8d b5 08 01 00 00 	lea    0x108(%r13),%rsi
    2519:	ba 38 07 00 00       	mov    $0x738,%edx
    251e:	4c 89 ef             	mov    %r13,%rdi
    2521:	e8 8a ec ff ff       	call   11b0 <memmove@plt>
    2526:	49 8d bd 38 07 00 00 	lea    0x738(%r13),%rdi
    252d:	ba ff 00 00 00       	mov    $0xff,%edx
    2532:	4c 89 e6             	mov    %r12,%rsi
    2535:	e8 16 eb ff ff       	call   1050 <strncpy@plt>
    253a:	41 c6 85 37 08 00 00 	movb   $0x0,0x837(%r13)
    2541:	00 
    2542:	49 89 9d 38 08 00 00 	mov    %rbx,0x838(%r13)
    2549:	48 89 df             	mov    %rbx,%rdi
    254c:	e8 d0 00 00 00       	call   2621 <with_limits>
    2551:	48 89 c3             	mov    %rax,%rbx
    2554:	eb 64                	jmp    25ba <curl_pool_acquire+0x152>
    2556:	be 48 08 00 00       	mov    $0x848,%esi
    255b:	bf 01 00 00 00       	mov    $0x1,%edi
    2560:	e8 7b eb ff ff       	call   10e0 <calloc@plt>
    2565:	49 89 c5             	mov    %rax,%r13
    2568:	48 85 c0             	test   %rax,%rax
    256b:	74 13                	je     2580 <curl_pool_acquire+0x118>
    256d:	48 89 c6             	mov    %rax,%rsi
    2570:	8b 3d 9e 6b 00 00    	mov    0x6b9e(%rip),%edi        # 9114 <g_pool_key>
    2576:	e8 b5 ec ff ff       	call   1230 <pthread_setspecific@plt>
    257b:	e9 2f ff ff ff       	jmp    24af <curl_pool_acquire+0x47>
    2580:	e8 eb eb ff ff       	call   1170 <curl_easy_init@plt>
    2585:	48 89 c7             	mov    %rax,%rdi
    2588:	e8 94 00 00 00       	call   2621 <with_limits>
    258d:	48 89 c3             	mov    %rax,%rbx
    2590:	eb 28                	jmp    25ba <curl_pool_acquire+0x152>
    2592:	48 63 db             	movslq %ebx,%rbx
    2595:	48 89 d8             	mov    %rbx,%rax
    2598:	48 c1 e0 05          	shl    $0x5,%rax
    259c:	48 01 d8             	add    %rbx,%rax
    259f:	49 8b 9c c5 00 01 00 	mov    0x100(%r13,%rax,8),%rbx
    25a6:	00 
    25a7:	48 89 df             	mov    %rbx,%rdi
    25aa:	e8 71 eb ff ff       	call   1120 <curl_easy_reset@plt>
    25af:	48 89 df             	mov    %rbx,%rdi
    25b2:	e8 6a 00 00 00       	call   2621 <with_limits>
    25b7:	48 89 c3             	mov    %rax,%rbx
    25ba:	48 89 d8             	mov    %rbx,%rax
    25bd:	5b                   	pop    %rbx
    25be:	5d                   	pop    %rbp
    25bf:	41 5c                	pop    %r12
    25c1:	41 5d                	pop    %r13
    25c3:	41 5e                	pop    %r14
    25c5:	c3                   	ret
    25c6:	48 98                	cltq
    25c8:	48 89 c2             	mov    %rax,%rdx
    25cb:	48 c1 e2 05          	shl    $0x5,%rdx
    25cf:	48 01 d0             	add    %rdx,%rax
    25d2:	49 8d 7c c5 00       	lea    0x0(%r13,%rax,8),%rdi
    25d7:	ba ff 00 00 00       	mov    $0xff,%edx
    25dc:	4c 89 e6             	mov    %r12,%rsi
    25df:	e8 6c ea ff ff       	call   1050 <strncpy@plt>
    25e4:	41 8b 85 40 08 00 00 	mov    0x840(%r13),%eax
    25eb:	48 63 c8             	movslq %eax,%rcx
    25ee:	48 89 ca             	mov    %rcx,%rdx
    25f1:	48 c1 e2 05          	shl    $0x5,%rdx
    25f5:	48 8d 34 0a          	lea    (%rdx,%rcx,1),%rsi
    25f9:	41 c6 84 f5 ff 00 00 	movb   $0x0,0xff(%r13,%rsi,8)
    2600:	00 00 
    2602:	49 89 9c f5 00 01 00 	mov    %rbx,0x100(%r13,%rsi,8)
    2609:	00 
    260a:	83 c0 01             	add    $0x1,%eax
    260d:	41 89 85 40 08 00 00 	mov    %eax,0x840(%r13)
    2614:	48 89 df             	mov    %rbx,%rdi
    2617:	e8 05 00 00 00       	call   2621 <with_limits>
    261c:	48 89 c3             	mov    %rax,%rbx
    261f:	eb 99                	jmp    25ba <curl_pool_acquire+0x152>

Disassembly of section .fini:
