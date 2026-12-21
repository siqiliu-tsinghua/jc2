module

public import J2.ThreeNinetyOne.Eleven.SepticJointTrack
public import J2.ThreeNinetyOne.Eleven.SepticJointProof
public import J2.ThreeNinetyOne.Eleven.SepticJointRules

/-! # The joint response columns in fourteen free coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Packed Check.LinearMod
namespace Slice

variable {x : ℕ → ResidueField O}

def heights (h : K[X]) (i : ℕ) : K :=
  if i < 16 then high2 h.coeff i else high3 h.coeff (i-16)

def lows (h : K[X]) (p q v z : K) (i : ℕ) : K :=
  if i < 16 then Joint.clean2 h.coeff p q v z i else Joint.clean3 h.coeff p q v z (i-16)

def vector (h : K[X]) (p q v z : K) (i : ℕ) : K :=
  if i < 31 then heights h i
  else if i < 62 then lows h p q v z (i-31)
  else if i = 62 then p^14 else if i = 63 then q*p^7 else if i = 64 then 7 else q^2

variable [CharP (ResidueField O) 7]

theorem track_eqs (y : Simultaneous h v z c e)
    (h₁ : h.coeff 1 = 2*p) (h₇ : h.coeff 7 = (lead true:K)) (h₁₄ : h.coeff 14 = 1+q)
    (hh : Match (Red O) 55 h.coeff (Joint.shape (ResidueField O) true))
    (fr : Scale O (point p q v z) d 58 x generators)
    (hr : ∀ i < 58, Red O (d*errors h (point p q v z) i) (x i)) :
    ∀ i < 56, Wide.Tracks fr (table i) 0 := by
  intro i hi
  have hh' := inputs layout hh y.one fr hr
  have T := Wide.rules (L:=layout) fr
  unfold table
  dsimp only
  split
  · have he := T.fourth hh' (23+i) (by omega)
    rw [pow4_eq,y.fourth _ (by omega) (by omega)] at he
    exact he
  split
  · have he := T.times (T.fourth hh') hh' (28+(i-32)) (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,y.fifth _ (by omega) (by omega)] at he
    exact he
  obtain ⟨hl,he⟩ := fixes (v:=v) (z:=z) h₁ h₇ h₁₄ (by omega : 53 ≤ i) hi
  exact Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [he,mul_zero]))

theorem track_clean (fr : Scale O (point p q v z) d 58 x generators)
    (hh : Match (Wide.Tracks fr) 55 (seed short) h.coeff) :
    Match (Wide.Tracks fr) 31 clean (lows h p q v z) := by
  have T := Wide.rules (L:=short) fr
  have hp : Wide.Tracks fr (Wide.input short 0 [(0,0,0,1,1)] (lit 0)) p :=
    Wide.exact_input fr rfl (by norm_num [Wide.named,Check.eval,Wide.eval_key,point])
  have hq : Wide.Tracks fr (Wide.input short 0 [(1,0,0,0,1)] (lit 0)) q :=
    Wide.exact_input fr rfl (by norm_num [Wide.named,Check.eval,Wide.eval_key,point])
  have hv : Wide.Tracks fr (Wide.input short 0 [(0,1,0,0,1)] (lit 0)) v :=
    Wide.exact_input fr rfl (by norm_num [Wide.named,Check.eval,Wide.eval_key,point])
  have hz : Wide.Tracks fr (Wide.input short 0 [(0,0,1,0,1)] (lit 0)) z :=
    Wide.exact_input fr rfl (by norm_num [Wide.named,Check.eval,Wide.eval_key,point])
  intro i hi
  unfold clean lows
  dsimp only
  split
  · exact T.remainder2 hh hp hq hv hz i (by omega)
  exact T.remainder3 hh hp hq hv hz (i-16) (by omega)

theorem track_obs (hh : Match (Red O) 55 h.coeff (Joint.shape (ResidueField O) true))
    (h₀ : h.coeff 0 = 1) (fr : Scale O (point p q v z) d 58 x generators)
    (hr : ∀ i < 58, Red O (d*errors h (point p q v z) i) (x i)) :
    ∀ i < 66, Red O (d*vector h p q v z i) (action 58 (packed obs) x i) := by
  intro i hi
  unfold vector
  split
  · refine Cut.assess (fr:=fr) (layer:=high i) ?_ (window fr) (High.entries ⟨i,by omega⟩)
    have T := Wide.rules (L:=layout) fr
    have ht := inputs layout hh h₀ fr hr
    unfold high heights
    split
    · exact T.extra2 ht i (by omega)
    exact T.extra3 ht (i-16) (by omega)
  split
  · have hc : Cut.Valid 58 generators shortKept (clean (i-31)) (obs (31+(i-31))) :=
      Clean.entries ⟨i-31,by omega⟩
    rw [Nat.add_sub_cancel' (by omega)] at hc
    exact Cut.assess (track_clean fr (inputs short hh h₀ fr hr) _ (by omega)) (small_window fr) hc
  split
  · subst i
    rw [Cut.read powers.1 (Packs.axis x (by decide))]
    exact power14 fr
  split
  · subst i
    rw [Cut.read powers.2.1 (Packs.axis x (by decide))]
    have hm : Red O (d*Check.value (point p q v z) 234375) (x 3) :=
      (fr.gen (234375,3) (by decide)).2
    rw [show 234375 = 3*5^7 by decide,Check.value_mul,Check.value_pow,
      Check.value_prime _ Nat.prime_three,Check.value_prime _ (by decide : Nat.Prime 5)] at hm
    exact hm
  split
  · subst i
    rw [Cut.read powers.2.2.1 (Packs.axis x (by decide))]
    exact fr.seven
  have : i = 65 := by omega
  subst i
  rw [Cut.read powers.2.2.2 (Packs.axis x (by decide))]
  exact square fr

theorem reduce [CharZero K] [IsAlgClosed K] (y : Simultaneous h v z c e)
    (h₁ : h.coeff 1 = 2*p) (h₇ : h.coeff 7 = (lead true:K)) (h₁₄ : h.coeff 14 = 1+q)
    (hh : Match (Red O) 55 h.coeff (Joint.shape (ResidueField O) true))
    (hp : Red O p 0) (hq : Red O q 0) (hv : Red O v 0) (hz : Red O z 0) :
    ∃ d, ∃ w : ℕ → ResidueField O, (∃ i < 14, w i ≠ 0) ∧
      ∀ i < 66, Red O (d*vector h p q v z i) (action 14 (packed values) w i) := by
  obtain ⟨d,x,hr,hn⟩ := nontrivial (errors h (point p q v z)) (by decide : 0 < 58) rfl O
  have fr := frame hp hq hv hz hr
  refine ⟨d,Cut.project (k:=44) (m:=14) (a:=inverse) (b:=original)
    (fun i => Inverse.entries i) (fun i => Observed.entries i) ?_
    (track_obs hh y.one fr hr) hn⟩
  intro i hi
  have ht := track_eqs y h₁ h₇ h₁₄ hh fr hr (selected i) (indices ⟨i,hi⟩)
  have hc : Cut.Valid 58 generators kept (table (selected i)) (original i) := Main.entries ⟨i,hi⟩
  exact (Cut.assess ht (window fr) hc).of_eq_zero (mul_zero _)

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
