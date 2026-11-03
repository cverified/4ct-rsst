ENTRY(_start)
SECTIONS
{
  . = 0x400000;
  .text : { *(.text) }
  . = ALIGN(0x10000);
  .data : { *(.data) }
  .bss : { *(.bss) }
  ASSERT(a_rest == a + a_datasize, "array a is not contiguous")
}
