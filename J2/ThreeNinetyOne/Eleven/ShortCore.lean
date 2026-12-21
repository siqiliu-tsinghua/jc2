module

public import J2.ThreeNinetyOne.Eleven.ShortMean

/-! # The truncated cubic system at the common scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

/-- Truncated equations at the common scale. -/
structure Core (g r w : K[X]) (v z a : K) : Prop where
  one : g.coeff 0 = 1
  unit : r.coeff 0 = 1
  dg : g.natDegree ≤ 6
  dr : r.natDegree ≤ 3
  eqn : 5*GD.radial r*g = 2*r*GD.radial g+C a*X^3*g
  cube : Agree 7 w (g^3)
  low : ∀ i < 3, low2 w.coeff 1 v z (2+i) = 0

/-- Extra conditions excluding the degenerate direction. -/
structure Full (f g r w : K[X]) (v z a : K) extends Core g r w v z a where
  seventh : f*g^2 = r^7
  df : f.natDegree ≤ 15
  mean : low2 w.coeff 1 v z 5 = 0 → meanSlot w.coeff 1 v z = 0
  active : a = 0 → v = 0 → z = 0 → False

theorem power7 [CharP K 7] (hu : g.coeff 0 = 1) : Agree 7 (g^7) 1 := by
  have ht := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show (g-1).coeff 0 = 0 by
    rw [coeff_sub,hu,coeff_one_zero,sub_self])) 7
  rwa [sub_pow_char _ _ (p:=7),one_pow] at ht

theorem truncated [CharP K 7] (hc : Cubic f g r a) (hg : g.coeff 0 = 1)
    (hw : w.coeff 0 = 1) (he : Agree 55 (w^4) f) : Agree 7 w (g^3) := by
  apply same_root (char_ne 4 (by decide)) hw (by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hg,one_pow])
  apply (he.lower (by decide : 7 ≤ 55)).trans
  have hh := (Agree.refl f).mul ((power7 hg).pow 2)
  rw [one_pow,mul_one,show f*(g^7)^2 = f*g^2*(g^3)^4 by ring,hc.seventh] at hh
  apply hh.symm.trans
  simpa only [one_mul] using (power7 hc.one).mul (Agree.refl ((g^3)^4))

theorem equation_scale (he : 5*GD.radial r*g = 2*r*GD.radial g+C a*X^3*g) (b : K) :
    5*GD.radial (Good.dilate b r)*Good.dilate b g =
      2*Good.dilate b r*GD.radial (Good.dilate b g)+C (a*b^3)*X^3*Good.dilate b g := by
  have ht := congrArg (Good.dilate b) he
  simp only [map_mul,map_add,map_pow,map_ofNat,Inner.radial_dilate,dilate_C,dilate_X] at ht
  rw [ht,map_mul,map_pow]
  ring

variable {R : Polynomial (ResidueField O)}

theorem Stage.full [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (st : Stage O f g h r t l w v z c e δ P Q H D) (sc : Zoom O δ v z ε B V Z)
    (hc : Cubic P Q R A) :
    Full (Good.dilate B P) (Good.dilate B Q) (Good.dilate B R) (Good.dilate B H)
      V Z (A*B^3) := by
  obtain ⟨x,y,s⟩ := st.fifth sc
  refine ⟨⟨by simp [coeff_dilate,st.frame.q],by simp [coeff_dilate,hc.one],
    (Good.dilate_degree ..).trans st.frame.dq,(Good.dilate_degree ..).trans hc.degree,
    equation_scale hc.eqn B,?_,fun _ hi => s.low st sc hi⟩,?_,
    (Good.dilate_degree ..).trans st.frame.dp,s.mean st sc,?_⟩
  · simpa only [map_pow] using agree_dilate
      (truncated hc st.frame.q st.roots.h0 st.roots.pow) B
  · simpa only [map_mul,map_pow] using congrArg (Good.dilate B) hc.seventh
  intro he
  exact sc.active (by
    by_contra hb
    exact mul_ne_zero hc.nz (pow_ne_zero _ hb) he)

end Short

end J2.ThreeNinetyOne.Eleven
