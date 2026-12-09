# Lean の公理一覧は複数行に折り返される。
function reject(message) {
    print "refinement type audit: " message > "/dev/stderr"
    failed = 1
}

function check_axioms(list, declaration, count, names, i) {
    count = list ~ /^[[:space:]]*$/ ? 0 : split(list, names, ",")
    for (i = 1; i <= count; i++) {
        sub(/^[[:space:]]+/, "", names[i])
        sub(/[[:space:]]+$/, "", names[i])
        if (names[i] != "propext" && names[i] != "Quot.sound" && names[i] != "Classical.choice")
            reject("unexpected axiom " names[i] " in " declaration)
    }
}

/declaration uses .sorry./ { reject("declaration uses sorry") }

/^Benitoite axiom scan:/ {
    if ($0 !~ /^Benitoite axiom scan: [1-9][0-9]* constants; axioms: \[.*\][[:space:]]*$/) {
        reject("malformed Benitoite axiom scan summary")
        next
    }
    if (++scans > 1) reject("duplicate Benitoite axiom scan summary")
    scan = $0
    sub(/^.* constants; axioms: \[/, "", scan)
    sub(/\][[:space:]]*$/, "", scan)
    check_axioms(scan, "Benitoite axiom scan")
    next
}

/ depends on axioms:/ {
    if (collecting) reject("unterminated axiom list for " declaration)
    declaration = $0
    sub(/ depends on axioms:.*/, "", declaration)
    sub(/^.* depends on axioms:[[:space:]]*/, "")
    if (!sub(/^\[/, "")) {
        reject("missing axiom list for " declaration)
        next
    }
    axioms = ""
    collecting = 1
}

collecting {
    axioms = axioms " " $0
    if (sub(/\][[:space:]]*$/, "", axioms)) {
        check_axioms(axioms, declaration)
        reports++
        collecting = 0
    }
    next
}

/ does not depend on any axioms$/ { reports++ }

END {
    if (collecting) reject("unterminated axiom list for " declaration)
    if (!reports) reject("no axiom reports")
    if (!local_audit && !scans) reject("missing Benitoite axiom scan summary")
    exit (failed ? 1 : 0)
}
