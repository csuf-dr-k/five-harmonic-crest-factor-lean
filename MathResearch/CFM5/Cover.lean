module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Rational Bernstein bounds and a checked subdivision tree for the phase charts. -/

set_option autoImplicit false
set_option linter.mathlibStandardSet false

@[expose] public section

namespace CFM.Five

/-- Numerators of harmonic cosine and sine coordinates over any ring. -/
def harmonic {K : Type*} [Ring K] (u v : K) : ℕ → K × K
  | 0 => (1, 0)
  | n + 1 =>
    let previous := harmonic u v n
    (u * previous.1 - v * previous.2, v * previous.1 + u * previous.2)

end CFM.Five

-- The Bernstein checker adapts CFM.Four (Apache-2.0), by Keaton Coletti and Pawel Kalczynski.
namespace CFM.Five.PhaseCover

def chartC {K : Type*} [Field K] (x : K) : K := (1 - x ^ 2) / (1 + x ^ 2)
def chartS {K : Type*} [Field K] (x : K) : K := 2 * x / (1 + x ^ 2)

def orient {K : Type*} [Ring K] (negative : Bool) (x : K) : K :=
  if negative then -x else x

def timeCoords {K : Type*} [Field K] (reciprocal : Bool) (z : K) (n : ℕ) : K × K :=
  harmonic (orient reciprocal (chartC z)) (chartS z) n

def phaseMode {K : Type*} [Field K] (reciprocal flip : Bool) (z : K) (n : ℕ) :
    K × K :=
  let p := timeCoords reciprocal z n
  if n = 3 then (p.1, -p.2) else (orient flip p.2, orient flip p.1)

def mode {K : Type*} [Field K] (a b x : K) : K := a * chartC x + b * chartS x

def sample {K : Type*} [Field K] (reciprocal flip4 flip5 : Bool) (z x y w v : K) : K :=
  let p₂ := phaseMode reciprocal false z 2
  let p₃ := phaseMode reciprocal false z 3
  let p₄ := phaseMode reciprocal flip4 z 4
  let p₅ := phaseMode reciprocal flip5 z 5
  chartS z + mode p₂.1 p₂.2 x + mode p₃.1 p₃.2 y + mode p₄.1 p₄.2 w + mode p₅.1 p₅.2 v

def crossMode {K : Type*} [Field K] (a b l u : K) : K :=
  (a * (1 - l * u) + b * (l + u)) / (1 + l * u)

def modeLB {K : Type*} [Field K] [LinearOrder K] (a b l u : K) : K :=
  min (mode a b l) (min (crossMode a b l u) (mode a b u))

-- A rational quadratic in the Bernstein basis is bounded below by its
-- least ratio of numerator and denominator coefficients.
theorem modeLB_le (a b l u x : ℝ) (hl : l ≤ x) (hu : x ≤ u)
    (hden : 0 < 1 + l * u) : modeLB a b l u ≤ mode a b x := by
  by_cases he : l = u
  · have hx : x = l := by linarith
    rw [hx]
    exact min_le_left _ _
  let m := modeLB a b l u
  have h₀ : 0 ≤ a * (1-l^2) + 2*b*l - m*(1+l^2) := by
    have h : m ≤ mode a b l := min_le_left _ _
    unfold mode chartC chartS at h
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h₁ : 0 ≤ a*(1-l*u) + b*(l+u) - m*(1+l*u) := by
    have h : m ≤ crossMode a b l u := (min_le_right _ _).trans (min_le_left _ _)
    rw [crossMode, le_div_iff₀ hden] at h
    linarith
  have h₂ : 0 ≤ a * (1-u^2) + 2*b*u - m*(1+u^2) := by
    have h : m ≤ mode a b u := (min_le_right _ _).trans (min_le_right _ _)
    unfold mode chartC chartS at h
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hsum : 0 ≤ (u-l)^2 * (a*(1-x^2) + 2*b*x - m*(1+x^2)) := by
    calc
      0 ≤ (u-x)^2 * (a*(1-l^2) + 2*b*l - m*(1+l^2)) +
          2*(u-x)*(x-l) * (a*(1-l*u) + b*(l+u) - m*(1+l*u)) +
          (x-l)^2 * (a*(1-u^2) + 2*b*u - m*(1+u^2)) := by
        positivity
      _ = _ := by ring
  have hp := nonneg_of_mul_nonneg_right hsum (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm he)))
  change m ≤ mode a b x
  unfold mode chartC chartS
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  linarith

structure Box where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  h : ℚ
  deriving DecidableEq

def Contains (B : Box) (x y w v : ℝ) : Prop :=
  (B.a : ℝ) ≤ x ∧ x ≤ B.b ∧ (B.c : ℝ) ≤ y ∧ y ≤ B.d ∧
    (B.e : ℝ) ≤ w ∧ w ≤ B.f ∧ (B.g : ℝ) ≤ v ∧ v ≤ B.h

def unit : Box := ⟨-1, 1, -1, 1, -1, 1, -1, 1⟩
def localBox : Box :=
  ⟨0.24187961, 0.25387961, -0.27027634, -0.25827634,
    -0.78246681, -0.77046681, 0.73681468, 0.74881468⟩
def threshold : ℚ := 2.343517

def left (B : Box) : Nat → Box
  | 0 => { B with b := (B.a + B.b) / 2 }
  | 1 => { B with d := (B.c + B.d) / 2 }
  | 2 => { B with f := (B.e + B.f) / 2 }
  | _ => { B with h := (B.g + B.h) / 2 }

def right (B : Box) : Nat → Box
  | 0 => { B with a := (B.a + B.b) / 2 }
  | 1 => { B with c := (B.c + B.d) / 2 }
  | 2 => { B with e := (B.e + B.f) / 2 }
  | _ => { B with g := (B.g + B.h) / 2 }

theorem midpoint_cover (B : Box) (axis : Nat) (x y w v : ℝ)
    (hx : Contains B x y w v) :
    Contains (left B axis) x y w v ∨ Contains (right B axis) x y w v := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hx
  rcases axis with _ | _ | _ | n
  · exact (le_total x (((B.a + B.b) / 2 : ℚ) : ℝ)).imp
      (fun h => ⟨ha, h, hc, hd, he, hf, hg, hh⟩) (fun h => ⟨h, hb, hc, hd, he, hf, hg, hh⟩)
  · exact (le_total y (((B.c + B.d) / 2 : ℚ) : ℝ)).imp
      (fun h => ⟨ha, hb, hc, h, he, hf, hg, hh⟩) (fun h => ⟨ha, hb, h, hd, he, hf, hg, hh⟩)
  · exact (le_total w (((B.e + B.f) / 2 : ℚ) : ℝ)).imp
      (fun h => ⟨ha, hb, hc, hd, he, h, hg, hh⟩) (fun h => ⟨ha, hb, hc, hd, h, hf, hg, hh⟩)
  · exact (le_total v (((B.g + B.h) / 2 : ℚ) : ℝ)).imp
      (fun h => ⟨ha, hb, hc, hd, he, hf, hg, h⟩) (fun h => ⟨ha, hb, hc, hd, he, hf, h, hh⟩)

def lowerBound {K : Type*} [Field K] [LinearOrder K]
    (flip4 flip5 neg : Bool) (z a b c d e f g h : K) : K :=
  let p₂ := phaseMode false false z 2
  let p₃ := phaseMode false false z 3
  let p₄ := phaseMode false flip4 z 4
  let p₅ := phaseMode false flip5 z 5
  orient neg (chartS z) + modeLB (orient neg p₂.1) (orient neg p₂.2) a b +
    modeLB (orient neg p₃.1) (orient neg p₃.2) c d +
    modeLB (orient neg p₄.1) (orient neg p₄.2) e f +
    modeLB (orient neg p₅.1) (orient neg p₅.2) g h

def PositiveDenominators (B : Box) : Prop :=
  0 < 1 + B.a * B.b ∧ 0 < 1 + B.c * B.d ∧ 0 < 1 + B.e * B.f ∧ 0 < 1 + B.g * B.h
  deriving Decidable

theorem lowerBound_le (flip4 flip5 neg : Bool) (z x y w v : ℝ) (B : Box)
    (h : Contains B x y w v) (hden : PositiveDenominators B) :
    lowerBound flip4 flip5 neg (z : ℝ) (B.a : ℝ) B.b B.c B.d B.e B.f B.g B.h ≤
      orient neg (sample false flip4 flip5 z x y w v) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hden
  have hr₁ : 0 < 1 + (B.a : ℝ) * B.b := by exact_mod_cast h₁
  have hr₂ : 0 < 1 + (B.c : ℝ) * B.d := by exact_mod_cast h₂
  have hr₃ : 0 < 1 + (B.e : ℝ) * B.f := by exact_mod_cast h₃
  have hr₄ : 0 < 1 + (B.g : ℝ) * B.h := by exact_mod_cast h₄
  let p₂ := phaseMode false false z 2
  let p₃ := phaseMode false false z 3
  let p₄ := phaseMode false flip4 z 4
  let p₅ := phaseMode false flip5 z 5
  have h₂' := modeLB_le (orient neg p₂.1) (orient neg p₂.2) _ _ _ ha hb hr₁
  have h₃' := modeLB_le (orient neg p₃.1) (orient neg p₃.2) _ _ _ hc hd hr₂
  have h₄' := modeLB_le (orient neg p₄.1) (orient neg p₄.2) _ _ _ he hf hr₃
  have h₅' := modeLB_le (orient neg p₅.1) (orient neg p₅.2) _ _ _ hg hh hr₄
  change orient neg (chartS z) + modeLB (orient neg p₂.1) (orient neg p₂.2) _ _ +
    modeLB (orient neg p₃.1) (orient neg p₃.2) _ _ +
    modeLB (orient neg p₄.1) (orient neg p₄.2) _ _ +
    modeLB (orient neg p₅.1) (orient neg p₅.2) _ _ ≤
    orient neg (chartS z + mode p₂.1 p₂.2 x + mode p₃.1 p₃.2 y +
      mode p₄.1 p₄.2 w + mode p₅.1 p₅.2 v)
  cases neg <;>
    simp only [orient, Bool.false_eq_true, ↓reduceIte, mode, neg_mul] at h₂' h₃' h₄' h₅' ⊢ <;>
    linarith

theorem cast_harmonic (u v : ℚ) (n : ℕ) :
    (((harmonic u v n).1 : ℚ) : ℝ) = (harmonic (u : ℝ) (v : ℝ) n).1 ∧
    (((harmonic u v n).2 : ℚ) : ℝ) = (harmonic (u : ℝ) (v : ℝ) n).2 := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih => simp only [harmonic, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, ih.1, ih.2, and_self]

theorem lowerBound_cast (flip4 flip5 neg : Bool) (z : ℚ) (B : Box) :
    ((lowerBound (K := ℚ) flip4 flip5 neg z B.a B.b B.c B.d B.e B.f B.g B.h : ℚ) : ℝ) =
      lowerBound flip4 flip5 neg (z : ℝ) (B.a : ℝ) B.b B.c B.d B.e B.f B.g B.h := by
  cases flip4 <;> cases flip5 <;> cases neg <;>
    norm_num only [lowerBound, modeLB, mode, crossMode, phaseMode, timeCoords, orient,
      Bool.false_eq_true, ↓reduceIte, Rat.cast_min, Rat.cast_add, Rat.cast_sub,
      Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat,
      (cast_harmonic _ _ _).1, (cast_harmonic _ _ _).2, chartC, chartS]

inductive Tree where
  | witness (z : ℚ) (negative : Bool)
  | localLeaf
  | split (low high : Tree)

def Subbox (A B : Box) : Prop :=
  B.a ≤ A.a ∧ A.b ≤ B.b ∧ B.c ≤ A.c ∧ A.d ≤ B.d ∧ B.e ≤ A.e ∧ A.f ≤ B.f ∧
    B.g ≤ A.g ∧ A.h ≤ B.h
  deriving Decidable

def check (flip4 flip5 : Bool) (B : Box) (axis : Nat) : Tree → Bool
  | .witness z neg => decide (PositiveDenominators B ∧
      threshold < lowerBound flip4 flip5 neg z B.a B.b B.c B.d B.e B.f B.g B.h)
  | .localLeaf => !flip4 && !flip5 && decide (Subbox B localBox)
  | .split low high =>
    check flip4 flip5 (left B axis) ((axis+1)%4) low &&
    check flip4 flip5 (right B axis) ((axis+1)%4) high

def Exterior (flip4 flip5 : Bool) (B : Box) : Prop :=
  ∀ x y w v : ℝ, Contains B x y w v →
    (flip4 = false ∧ flip5 = false ∧ Contains localBox x y w v) ∨
      ∃ z : ℝ, (threshold : ℝ) < |sample false flip4 flip5 z x y w v|

theorem exterior_split (flip4 flip5 : Bool) (B : Box) (axis : Nat)
    (hl : Exterior flip4 flip5 (left B axis)) (hr : Exterior flip4 flip5 (right B axis)) :
    Exterior flip4 flip5 B := by
  intro x y w v h
  exact (midpoint_cover B axis x y w v h).elim (hl x y w v) (hr x y w v)

theorem check_sound (flip4 flip5 : Bool) (B : Box) (axis : Nat) (tree : Tree)
    (hcheck : check flip4 flip5 B axis tree = true) : Exterior flip4 flip5 B := by
  induction tree generalizing B axis with
  | witness z neg =>
    intro x y w v hx
    obtain ⟨hden, h⟩ := of_decide_eq_true hcheck
    have hp : (threshold : ℝ) <
        lowerBound flip4 flip5 neg (z : ℝ) (B.a : ℝ) B.b B.c B.d B.e B.f B.g B.h := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr h
      rwa [lowerBound_cast] at hcast
    refine Or.inr ⟨z, hp.trans_le ((lowerBound_le flip4 flip5 neg _ _ _ _ _ _ hx hden).trans ?_)⟩
    cases neg
    · exact le_abs_self _
    · exact neg_le_abs _
  | localLeaf =>
    intro x y w v hx
    obtain ⟨hf, h⟩ := Bool.and_eq_true_iff.mp hcheck
    obtain ⟨hf₄, hf₅⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨ha,hb,hc,hd,he,hf',hg,hh⟩ := of_decide_eq_true h
    obtain ⟨hxa,hxb,hxc,hxd,hxe,hxf,hxg,hxh⟩ := hx
    exact Or.inl ⟨by simpa using hf₄, by simpa using hf₅,
      (by exact_mod_cast ha : (localBox.a : ℝ) ≤ B.a).trans hxa, hxb.trans (by exact_mod_cast hb),
      (by exact_mod_cast hc : (localBox.c : ℝ) ≤ B.c).trans hxc, hxd.trans (by exact_mod_cast hd),
      (by exact_mod_cast he : (localBox.e : ℝ) ≤ B.e).trans hxe, hxf.trans (by exact_mod_cast hf'),
      (by exact_mod_cast hg : (localBox.g : ℝ) ≤ B.g).trans hxg, hxh.trans (by exact_mod_cast hh)⟩
  | split low high ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hcheck
    exact exterior_split flip4 flip5 B axis (ihl _ _ hl) (ihr _ _ hr)

end CFM.Five.PhaseCover
