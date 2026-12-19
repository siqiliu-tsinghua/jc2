module

public import J2.ThreeEightyFour.HalfTop
public import J2.Minors.RankOne
public import J2.Residue.SelectRational
public import J2.GD.TerminalValue
public import J2.Residue.NextAmplitude

/-! # Four principal minors and the isolation of the first sixteen moment coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z u v : K} {H A B f g s : K[X]} {i j k : ℕ}

structure Cap (M : ℕ → K[X]) : Prop where
  first : (M 0).natDegree ≤ 12
  second : (Minors.principalDet M 2).natDegree ≤ 25
  third : (Minors.principalDet M 3).natDegree ≤ 39
  fourth : (Minors.principalDet M 4).natDegree ≤ 54

def Values (P Q : Plane K) (M : ℕ → K[X]) : Prop :=
  ∀ i : ℕ, i ≤ 15 → ∀ j : ℕ, Value P (y K^j*Q) 46 100 i ((M j).coeff i)

theorem Column.value {B S : Plane K}
    (h : Column P Q R H J) (ht : Piece P (y K^j*Q) B S (56) 100)
    (hb : border B = border P) (hi : i ≤ 15) :
    Value P (y K^j*Q) 46 100 i (entry S i (56-1)) := by
  have hs : RationalSource P (y K^j*Q) 24 36 3 :=
    ⟨P,1,24,by decide,(pow_one _).symm,rfl,h.toData.source.multiple _⟩
  have hr (z : K) : (border B).rootMultiplicity z = 2*H.rootMultiplicity z := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have hv := ht.select_rational (show (border B).rootMultiplicity 0 = 46 by
    rw [hr,h.root]) (by decide) (by decide)
    (by omega : i+2*24 < 100) hs (by
      intro z hz _
      rw [hr]
      have := h.light z hz
      interval_cases h₁ : H.rootMultiplicity z <;> norm_num <;> omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

open Minors (forward principal_degree principal_indices principalDet block) in
theorem Column.moments (h : Column P Q R H J) :
    ∃ M, Cap M ∧ Values P Q M := by
  have t : Residue.Table P Q R 56 84 5 := h.table
  choose T u using MomentOrder.moment_table t (by decide) (by decide)
  refine ⟨forward T 56,?_,?_⟩
  case refine_2 =>
    intro i hi j
    rw [forward,slice_coeff]
    exact h.value ((u j).forward 100) rfl hi
  have hs : Source (invert 5 56 P) (invert 5 84 Q) 256 384 2 :=
    t.source h.toData.source (by decide) (by decide) (by decide)
  have h (l d : ℕ) (hh : ((↑(l+1:ℕ):ℤ)*256 + ↑((l+1)*145+(l+1)*l*5) - d - 1 -
        ↑(l+1:ℕ)*384)*56 < (↑(l+1:ℕ):ℤ)*↑(l+1:ℕ)*256) :
      (principalDet (forward T 56) (l+1)).natDegree ≤ d :=
    principal_degree t u (by decide) (k := 145) (by decide) (MomentOrder.ratio_of_source hs) (by decide)
      (N := (l+1)*145+(l+1)*l*5) (by rw [principal_indices]) hh
  refine ⟨?_,h 1 _ (by decide),h 2 _ (by decide),
    h 3 _ (by decide)⟩
  simpa [principalDet,Matrix.det_fin_one,block] using h 0 12 (by decide)

theorem weight_y (K : Type*) [Field K] (j : ℕ) :
    Bound (inward 1 2) (y K^j) (-(j:ℤ)) := by
  simpa using (bound_y K (inward 1 2)).pow j

theorem expandAt_y (K : Type*) [Field K] (j : ℕ) :
    expandAt j (y K^j) = vertical (X^j) := by
  apply mul_left_cancel₀ (pow_ne_zero j (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  refine (zoom_eq (a := 1) (b := 2) (weight_y K j)).symm.trans ?_
  rw [map_pow,map_pow,vertical_X]
  simp [zoom,mul_pow]

namespace Site

variable {v : K} {N : ℕ} (a : Site P Q f g s u J)
    (h : Value P (y K^j*Q) 46 N i v) (hn : 100 ≤ N)
include a h hn

omit [CharZero K] [IsAlgClosed K] in
theorem next (hi : i ≤ 15) (he : k+(j+69) = 2*i+45) :
    AtIndex (expandAt 46 P) (vertical (X^j)*expandAt 69 Q) 46 3 k v := by
  have hq : Bound (inward 1 2) (y K^j*Q) (-((1:ℕ)*↑(j+69:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul a.q
  have hv := h.next (M := 3) (n := j+69) (by decide)
    (by decide : 0 < 1) (by decide : 0 < 2) a.p hq (j := k) (by omega) (by omega)
  have hh : expandAt (j+69) (y K^j*Q) = vertical (X^j)*expandAt 69 Q := by
    rw [← expandAt_y,expandAt,Nat.cast_add,neg_add]
    exact (weight_y K j).reindex_mul a.q 1
  simp only [Nat.cast_one,one_mul] at hv
  exact hh ▸ (show AtIndex (expandAt 46 P) (expandAt (j+69) (y K^j*Q)) 46 3 k v from hv)

omit [CharZero K] [IsAlgClosed K] in
theorem edge (hi : i ≤ 15) (he : j+69 = 2*i+45) :
    Amplitude (border (expandAt 46 P)) (X^j*border (expandAt 69 Q)) v := by
  obtain ⟨B,R,hp,hr⟩ := a.next h hn hi (k := 0) (j := j) (by omega)
  have hd : (border (expandAt 46 P)).natDegree = 46 := a.term.da
  have hn : border (expandAt 46 P) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    contradiction
  obtain ⟨T,w,rfl,_,ht,hc,hdv⟩ := hp.lead_coeff (by decide : 0 < 3) hd hn
    (L := 0) (D := vertical (X^j)*expandAt 69 Q) (by simp)
  rw [map_mul,border_vertical] at hdv
  exact ⟨T,by
    rw [hd]
    by_cases hn : T = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr ht,
    by rw [hd,hc,hr,← coeff_natDegree,hd],hdv⟩

omit [IsAlgClosed K] in
theorem diagonal (hi : i ≤ 15) (he : j+69 = 2*i+45) :
    v = u*s.coeff i := by
  have hd : (border (expandAt 46 P)).natDegree = 46 := a.term.da
  obtain ⟨T,ht,hc,hdv⟩ := a.edge h hn hi he
  rw [← coeff_natDegree,hd] at hc
  rw [hd] at ht
  have h₁ := a.term.coefficient (p := 1) (j := 1) (w := j) (d := i) (e := 1)
    (v := v) (R := T) (by decide) (by omega) (by omega) rfl
    (by omega) (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht))
    (by simpa only [pow_one] using hc) (by simpa only [pow_one] using hdv)
    (a.jet.lower (by omega))
  rw [pow_one,pow_one] at h₁
  apply mul_right_cancel₀ (pow_ne_zero 2 a.term.unit)
  linear_combination -h₁

end Site

namespace Values

variable {M : ℕ → K[X]} (h : Values P Q M) (a : Site P Q f g s u J)
include h a

omit [CharZero K] [IsAlgClosed K] in
theorem next (hi : i ≤ 15) (he : k+(j+69) = 2*i+45) :
    AtIndex (expandAt 46 P) (vertical (X^j)*expandAt 69 Q) 46 3 k ((M j).coeff i) :=
  a.next (h i hi j) le_rfl (by omega) he

omit [CharZero K] [IsAlgClosed K] in
theorem edge (hi : i ≤ 15) (he : j+69 = 2*i+45) :
    Amplitude (border (expandAt 46 P)) (X^j*border (expandAt 69 Q)) ((M j).coeff i) :=
  a.edge (h i hi j) le_rfl (by omega) he

omit [IsAlgClosed K] in
theorem diagonal (hi : i ≤ 15) (he : j+69 = 2*i+45) :
    (M j).coeff i = u*s.coeff i :=
  a.diagonal (h i hi j) le_rfl (by omega) he

omit [CharZero K] [IsAlgClosed K] in
omit [IsAlgClosed K] in
theorem early (hi : i ≤ 15) (hj : j ≤ 12) (hl : 2*i+45 < j+69) : (M j).coeff i = 0 := by
  have hw : Bound (inward 1 2) (y K^j*Q) (-((1:ℕ)*↑(j+69:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul a.q
  exact (h i hi j).early (by decide) (by decide : 0 < 1) (by decide : 0 < 2)
    a.p hw (by omega) (by omega)

end Values

end J2.ThreeEightyFour.Half
