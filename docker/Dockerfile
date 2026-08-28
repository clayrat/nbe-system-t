FROM rocq/rocq-prover:9.1

USER root

RUN printf '%s\n' '#!/usr/bin/env sh' 'exec rocq compile "$@"' > /usr/local/bin/coqc \
    && chmod +x /usr/local/bin/coqc \
    && printf '%s\n' '#!/usr/bin/env sh' 'exec rocq dep "$@"' > /usr/local/bin/coqdep \
    && chmod +x /usr/local/bin/coqdep \
    && printf '%s\n' '#!/usr/bin/env sh' 'exec rocq makefile "$@"' > /usr/local/bin/coq_makefile \
    && chmod +x /usr/local/bin/coq_makefile

USER rocq

WORKDIR /workspace

CMD ["bash"]
