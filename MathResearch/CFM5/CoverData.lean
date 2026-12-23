/-
Copyright (c) 2026 Keaton Coletti and Pawel Kalczynski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keaton Coletti, Pawel Kalczynski
-/
module

public import MathResearch.CFM5.CoverPart0
public import MathResearch.CFM5.CoverPart1
public import MathResearch.CFM5.CoverPart2
public import MathResearch.CFM5.CoverPart3
public import MathResearch.CFM5.CoverPart4
public import MathResearch.CFM5.CoverPart5
public import MathResearch.CFM5.CoverPart6
public import MathResearch.CFM5.CoverPart7

/-! Assembly of the exact rational phase-cover certificates. -/

set_option linter.mathlibStandardSet false
set_option Elab.async false

namespace CFM.Five.PhaseCover

-- Cover 0: 684 leaves.
private theorem cover0L : Exterior true true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover0L_checked
private theorem cover0R : Exterior true true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover0R_checked

private theorem cover0 : Exterior true true (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true true (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 (hl.symm ▸ cover0L) (hr.symm ▸ cover0R)

public theorem cover0_unit : Exterior true true unit := cover0

-- Cover 1: 2688 leaves.
private theorem cover1LL : Exterior true false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover1LL_checked
private theorem cover1LR : Exterior true false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1LR_checked

private theorem cover1L : Exterior true false (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover1LL) (hr.symm ▸ cover1LR)

private theorem cover1RLL : Exterior true false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := cover1RLL_checked
private theorem cover1RLRL : Exterior true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := cover1RLRL_checked
private theorem cover1RLRRLL : Exterior true false (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := cover1RLRRLL_checked
private theorem cover1RLRRLRL : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := cover1RLRRLRL_checked
private theorem cover1RLRRLRR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := cover1RLRRLRR_checked

private theorem cover1RLRRLR : Exterior true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (1 / 2), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLRRLRL) (hr.symm ▸ cover1RLRRLRR)


private theorem cover1RLRRL : Exterior true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover1RLRRLL) (hr.symm ▸ cover1RLRRLR)

private theorem cover1RLRRR : Exterior true false (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := cover1RLRRR_checked

private theorem cover1RLRR : Exterior true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover1RLRRL) (hr.symm ▸ cover1RLRRR)


private theorem cover1RLR : Exterior true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (0), (1), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover1RLRL) (hr.symm ▸ cover1RLRR)


private theorem cover1RL : Exterior true false (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover1RLL) (hr.symm ▸ cover1RLR)

private theorem cover1RR : Exterior true false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover1RR_checked

private theorem cover1R : Exterior true false (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover1RL) (hr.symm ▸ cover1RR)


private theorem cover1 : Exterior true false (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split true false (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 (hl.symm ▸ cover1L) (hr.symm ▸ cover1R)

public theorem cover1_unit : Exterior true false unit := cover1

-- Cover 2: 1404 leaves.
private theorem cover2L : Exterior false true (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := cover2L_checked
private theorem cover2RL : Exterior false true (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover2RL_checked
private theorem cover2RR : Exterior false true (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover2RR_checked

private theorem cover2R : Exterior false true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover2RL) (hr.symm ▸ cover2RR)


private theorem cover2 : Exterior false true (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false true (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 (hl.symm ▸ cover2L) (hr.symm ▸ cover2R)

public theorem cover2_unit : Exterior false true unit := cover2

-- Cover 3: 6558 leaves.
private theorem cover3LL : Exterior false false (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := cover3LL_checked
private theorem cover3LR : Exterior false false (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3LR_checked

private theorem cover3L : Exterior false false (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(-1), (0), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover3LL) (hr.symm ▸ cover3LR)

private theorem cover3RLLL : Exterior false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := cover3RLLL_checked
private theorem cover3RLLRLL : Exterior false false (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := cover3RLLRLL_checked
private theorem cover3RLLRLRLL : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := cover3RLLRLRLL_checked
private theorem cover3RLLRLRLRLLLLL : Exterior false false (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLL_checked
private theorem cover3RLLRLRLRLLLLRL : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRL_checked
private theorem cover3RLLRLRLRLLLLRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRL_checked
private theorem cover3RLLRLRLRLLLLRRRL : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := cover3RLLRLRLRLLLLRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRL : Exterior false false (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRLL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRLL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRLR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRLR_checked

private theorem cover3RLLRLRLRLLLLRRRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRLR)

private theorem cover3RLLRLRLRLLLLRRRRRRRL : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRL : Exterior false false (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRL : Exterior false false (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL : Exterior false false (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL_checked
private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR_checked

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRR : Exterior false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-101 / 128), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-101 / 128), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLR : Exterior false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-35 / 128), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 = (⟨(31 / 128), (1 / 4), (-35 / 128), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(15 / 64), (31 / 128), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 = (⟨(31 / 128), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRLR)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR_checked

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRLR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (47 / 64)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (47 / 64), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRL : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-51 / 64), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-51 / 64), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRLR)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRRR : Exterior false false (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRLRRR_checked

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLRR : Exterior false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-17 / 64), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 = (⟨(15 / 64), (1 / 4), (-17 / 64), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRLR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(7 / 32), (15 / 64), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 = (⟨(15 / 64), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRRRL : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (23 / 32)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (23 / 32), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRLR)

private theorem cover3RLLRLRLRLLLLRRRRRRRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRLLLLRRRRRRRRRRR_checked

private theorem cover3RLLRLRLRLLLLRRRRRRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRRR : Exterior false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(7 / 32), (1 / 4), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(3 / 16), (7 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(7 / 32), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRRR : Exterior false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(3 / 16), (1 / 4), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRRR)


private theorem cover3RLLRLRLRLLLLRRRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (3 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(3 / 16), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLRRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRRR)


private theorem cover3RLLRLRLRLLLLRRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLLRRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRRR)


private theorem cover3RLLRLRLRLLLLRR : Exterior false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLLLRRL) (hr.symm ▸ cover3RLLRLRLRLLLLRRR)


private theorem cover3RLLRLRLRLLLLR : Exterior false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 8), (1 / 4), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLLLLRL) (hr.symm ▸ cover3RLLRLRLRLLLLRR)


private theorem cover3RLLRLRLRLLLL : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(0), (1 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 8), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRLLLLL) (hr.symm ▸ cover3RLLRLRLRLLLLR)

private theorem cover3RLLRLRLRLLLR : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover3RLLRLRLRLLLR_checked

private theorem cover3RLLRLRLRLLL : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRLLLL) (hr.symm ▸ cover3RLLRLRLRLLLR)

private theorem cover3RLLRLRLRLLR : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRLLR_checked

private theorem cover3RLLRLRLRLL : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRLLL) (hr.symm ▸ cover3RLLRLRLRLLR)

private theorem cover3RLLRLRLRLR : Exterior false false (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRLR_checked

private theorem cover3RLLRLRLRL : Exterior false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(0), (1 / 4), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRLL) (hr.symm ▸ cover3RLLRLRLRLR)

private theorem cover3RLLRLRLRRLLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLL_checked
private theorem cover3RLLRLRLRRLLLLRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRL_checked
private theorem cover3RLLRLRLRRLLLLRRL : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := cover3RLLRLRLRRLLLLRRL_checked
private theorem cover3RLLRLRLRRLLLLRRRLL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLL_checked
private theorem cover3RLLRLRLRRLLLLRRRLRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRL_checked
private theorem cover3RLLRLRLRRLLLLRRRLRRL : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRL_checked
private theorem cover3RLLRLRLRRLLLLRRRLRRRLL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLL_checked
private theorem cover3RLLRLRLRRLLLLRRRLRRRLRL : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLRL_checked
private theorem cover3RLLRLRLRRLLLLRRRLRRRLRR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRLRR_checked

private theorem cover3RLLRLRLRRLLLLRRRLRRRLR : Exterior false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-25 / 32), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-25 / 32), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLRR)


private theorem cover3RLLRLRLRRLLLLRRRLRRRL : Exterior false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-9 / 32), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (9 / 32), (-9 / 32), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRLR)

private theorem cover3RLLRLRLRRLLLLRRRLRRRR : Exterior false false (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRLRRRR_checked

private theorem cover3RLLRLRLRRLLLLRRRLRRR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (9 / 32), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 = (⟨(9 / 32), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRRR)


private theorem cover3RLLRLRLRRLLLLRRRLRR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (11 / 16)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (11 / 16), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRRR)


private theorem cover3RLLRLRLRRLLLLRRRLR : Exterior false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-13 / 16), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-13 / 16), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLRR)


private theorem cover3RLLRLRLRRLLLLRRRL : Exterior false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-5 / 16), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (5 / 16), (-5 / 16), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRLL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRLR)

private theorem cover3RLLRLRLRRLLLLRRRR : Exterior false false (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLLRRRR_checked

private theorem cover3RLLRLRLRRLLLLRRR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (5 / 16), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 = (⟨(5 / 16), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLLRRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRRR)


private theorem cover3RLLRLRLRRLLLLRR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (5 / 8)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (5 / 8), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLLLRRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRRR)


private theorem cover3RLLRLRLRRLLLLR : Exterior false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-7 / 8), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-7 / 8), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLLLLRL) (hr.symm ▸ cover3RLLRLRLRRLLLLRR)


private theorem cover3RLLRLRLRRLLLL : Exterior false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-3 / 8), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 = (⟨(1 / 4), (3 / 8), (-3 / 8), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRLLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLLR)

private theorem cover3RLLRLRLRRLLLR : Exterior false false (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := cover3RLLRLRLRRLLLR_checked

private theorem cover3RLLRLRLRRLLL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(1 / 4), (3 / 8), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 = (⟨(3 / 8), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRRLLLL) (hr.symm ▸ cover3RLLRLRLRRLLLR)

private theorem cover3RLLRLRLRRLLR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := cover3RLLRLRLRRLLR_checked

private theorem cover3RLLRLRLRRLL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (3 / 4)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (3 / 4), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLRRLLL) (hr.symm ▸ cover3RLLRLRLRRLLR)

private theorem cover3RLLRLRLRRLR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRRLR_checked

private theorem cover3RLLRLRLRRL : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-3 / 4), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRLRRLL) (hr.symm ▸ cover3RLLRLRLRRLR)

private theorem cover3RLLRLRLRRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := cover3RLLRLRLRRR_checked

private theorem cover3RLLRLRLRR : Exterior false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 2), (-1 / 4), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 = (⟨(1 / 4), (1 / 2), (-1 / 4), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLRLRRL) (hr.symm ▸ cover3RLLRLRLRRR)


private theorem cover3RLLRLRLR : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(0), (1 / 4), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 = (⟨(1 / 4), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRLRLRL) (hr.symm ▸ cover3RLLRLRLRR)


private theorem cover3RLLRLRL : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1 / 2)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (1 / 2), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLRLRLL) (hr.symm ▸ cover3RLLRLRLR)

private theorem cover3RLLRLRR : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := cover3RLLRLRR_checked

private theorem cover3RLLRLR : Exterior false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (-1 / 2), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1 / 2), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLLRLRL) (hr.symm ▸ cover3RLLRLRR)


private theorem cover3RLLRL : Exterior false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1), (-1 / 2), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 = (⟨(0), (1 / 2), (-1 / 2), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 1 (hl.symm ▸ cover3RLLRLL) (hr.symm ▸ cover3RLLRLR)

private theorem cover3RLLRR : Exterior false false (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := cover3RLLRR_checked

private theorem cover3RLLR : Exterior false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(0), (1 / 2), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 = (⟨(1 / 2), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) 0 (hl.symm ▸ cover3RLLRL) (hr.symm ▸ cover3RLLRR)


private theorem cover3RLL : Exterior false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (0)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 = (⟨(0), (1), (-1), (0), (-1), (0), (0), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) 3 (hl.symm ▸ cover3RLLL) (hr.symm ▸ cover3RLLR)

private theorem cover3RLR : Exterior false false (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := cover3RLR_checked

private theorem cover3RL : Exterior false false (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (-1), (0), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 = (⟨(0), (1), (-1), (0), (0), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) 2 (hl.symm ▸ cover3RLL) (hr.symm ▸ cover3RLR)

private theorem cover3RR : Exterior false false (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := cover3RR_checked

private theorem cover3R : Exterior false false (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (-1), (0), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 = (⟨(0), (1), (0), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 1 (hl.symm ▸ cover3RL) (hr.symm ▸ cover3RR)


private theorem cover3 : Exterior false false (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by
  have hl : left (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(-1), (0), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  have hr : right (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 = (⟨(0), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) := by decide +kernel
  exact exterior_split false false (⟨(-1), (1), (-1), (1), (-1), (1), (-1), (1)⟩ : Box) 0 (hl.symm ▸ cover3L) (hr.symm ▸ cover3R)

public theorem cover3_unit : Exterior false false unit := cover3

end CFM.Five.PhaseCover
