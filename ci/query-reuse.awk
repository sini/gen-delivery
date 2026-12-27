/^  projectNodes =/ {
    starts++
    inside = 1
    next
}
inside && /^  [A-Za-z_][A-Za-z0-9_']* =/ {
    ends++
    inside = 0
}
{
    n = gsub(/scope[.]wellFormed/, "&")
    total += n
    if (inside) nested += n
}
END {
    printf "query-reuse: %d of %d scope.wellFormed calls inside projectNodes\n", nested, total
    if (starts != 1 || ends != 1 || total != 3) exit 2
    if (nested != 0) exit 1
}
