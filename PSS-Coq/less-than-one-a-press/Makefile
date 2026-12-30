COQMAKEFILE := CoqMakefile
COQBIN ?=
COQMAKEFILE_CMD ?= $(COQBIN)coq_makefile
SSL := ../../SSL-Coq/less-than-one-a-press
UNITS := mario_step surface_collision surface_load mario_actions_moving mario_actions_cutscene mario_actions_airborne mario_actions_stationary mario math_util level_update interaction behavior_actions behavior_data object_collision
SHARED := $(foreach version,us jp,$(foreach unit,$(UNITS),generated/$(version)_$(unit).vo))
AUDIT_VO_TARGETS ?= proofs/MainTheorem.vo

.PHONY: all shared generated verify-generated proofs audit-build check check-discipline
all: proofs

shared:
	cd $(SSL) && bash pipeline/build.sh audit-build AUDIT_VO_TARGETS="$(SHARED)"

generated:
	bash pipeline/generate-clight.sh

verify-generated:
	bash pipeline/generate-clight.sh --check

$(COQMAKEFILE): _CoqProject
	$(COQMAKEFILE_CMD) -f _CoqProject -o $(COQMAKEFILE)

proofs: shared $(COQMAKEFILE)
	$(MAKE) -f $(COQMAKEFILE)

audit-build: shared $(COQMAKEFILE)
	$(MAKE) -f $(COQMAKEFILE) $(AUDIT_VO_TARGETS)

check check-discipline:
	bash pipeline/discipline-check.sh --full-build
