#!/bin/bash
CP=$(find ~/.cache/coursier -name "*.jar" 2>/dev/null | grep -v "sbt\|scala3-compiler\|sources" | grep -vE "scala-library-2|_2.12" | tr '\n' ':')
PATH=/tmp/solvers/bin:$PATH timeout 100 java -cp /tmp/inoxc/target/scala-3.10.1/classes:$CP inox.Main --solvers=smt-cvc5 --no-colors "$@"
