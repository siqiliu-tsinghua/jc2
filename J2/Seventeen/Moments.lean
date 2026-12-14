module

public import J2.Seventeen.Column
public import J2.Residue.NextAmplitude
public import J2.GD.TerminalValue
public import J2.Quintic.Shift

/-! # The single table of positive and exterior moments -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {M : ℕ → ℕ → K}

def Moments (m γ : ℕ) (P Q : Plane K) (M : ℕ → ℕ → K) : Prop :=
  ∀ j : ℕ, ∃ S, Table P (y K^j*Q) S (2*m) (j+3*m) γ ∧
    ∀ i, entry S i (2*m-1) = M i j

theorem Column.moments (h : Column m γ P Q R H J) (hg : 0 < γ) :
    ∃ M, Moments m γ P Q M := by
  have ht (j : ℕ) : ∃ S, Table P (y K^j*Q) S (2*m) (j+3*m) γ := by
    have hy : Level (dir 1 γ) (y K) 1 := by simpa [Level] using bound_y K (dir 1 γ)
    simpa only [one_mul,mul_one,pow_one] using h.table.power_table (by decide : 0 < 1)
      (by have := h.multiple; omega) hg (level_pow hy j)
  choose S hs using ht
  exact ⟨fun i j => entry (S j) i (2*m-1),fun j => ⟨S j,hs j,fun _ => rfl⟩⟩

/-- Only the entries through order eight are used by the local variations. -/
def Values (P Q : Plane K) (M : ℕ → ℕ → K) : Prop :=
  ∀ i : ℕ, i ≤ 8 → ∀ j : ℕ, Value P (y K^j*Q) 34 100 i (M i j)

theorem Marked.value [CharZero K] [IsAlgClosed K] {B S : Plane K}
    (h : Marked m P Q H J) (ht : Piece P (y K^j*Q) B S (2*m) 100)
    (hb : border B = border P) (hi : i ≤ 8) :
    Value P (y K^j*Q) 34 100 i (entry S i (2*m-1)) := by
  have hs : RationalSource P (y K^j*Q) 12 18 2 :=
    ⟨P,1,12,by decide,(pow_one _).symm,rfl,h.source.multiple _⟩
  have hr (z : K) : (border B).rootMultiplicity z = 2*H.rootMultiplicity z := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have hv := ht.select_rational (show (border B).rootMultiplicity 0 = 34 by
    rw [hr,h.root]) (by decide) (by have := h.multiple; omega)
    (by omega : i+2*12 < 100) hs (by
      intro z hz _
      rw [hr]
      have := h.light z hz
      interval_cases h₁ : H.rootMultiplicity z <;> norm_num <;> omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

theorem Column.values [CharZero K] [IsAlgClosed K]
    (h : Column m γ P Q R H J) (t : Moments m γ P Q M) : Values P Q M := by
  intro i hi j
  obtain ⟨S,ht,he⟩ := t j
  rw [← he]
  exact h.marked.value (ht.forward 100) rfl hi

theorem weight_y (K : Type*) [Field K] (j : ℕ) :
    Bound (inward 1 3) (y K^j) (-(j:ℤ)) := by
  simpa using (bound_y K (inward 1 3)).pow j

theorem ramify_y (K : Type*) [Field K] (j : ℕ) :
    ramify j (y K^j) = vertical (X^j) := by
  apply mul_left_cancel₀ (pow_ne_zero j (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
  refine (zoom_eq (a := 1) (b := 3) (weight_y K j)).symm.trans ?_
  rw [map_pow,map_pow,vertical_X]
  simp [zoom,mul_pow]

namespace Site

variable [CharZero K] {v : K} {N : ℕ} (a : Site P Q f g s u J)
    (h : Value P (y K^j*Q) 34 N i v) (hn : 100 ≤ N)
include a h hn

omit [CharZero K] in
theorem next (hi : i ≤ 9) (he : k+(j+51) = 3*i+33) :
    AtIndex (ramify 34 P) (vertical (X^j)*ramify 51 Q) 34 3 k v := by
  have hq : Bound (inward 1 3) (y K^j*Q) (-((1:ℕ)*↑(j+51:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul a.q
  have hv := h.next (M := 3) (n := j+51) (by decide)
    (by decide : 0 < 1) (by decide : 0 < 3) a.p hq (j := k) (by omega) (by omega)
  have hh : ramify (j+51) (y K^j*Q) = vertical (X^j)*ramify 51 Q := by
    rw [← ramify_y,ramify,Nat.cast_add,neg_add]
    exact (weight_y K j).reindex_mul a.q 1
  simp only [Nat.cast_one,one_mul] at hv
  exact hh ▸ (show AtIndex (ramify 34 P) (ramify (j+51) (y K^j*Q)) 34 3 k v from hv)

omit [CharZero K] in
theorem edge (hi : i ≤ 9) (he : j+51 = 3*i+33) :
    Amplitude (border (ramify 34 P)) (X^j*border (ramify 51 Q)) v := by
  obtain ⟨B,R,hp,hr⟩ := a.next h hn hi (k := 0) (j := j) (by omega)
  have hd : (border (ramify 34 P)).natDegree = 34 := a.term.da
  have hn : border (ramify 34 P) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    contradiction
  obtain ⟨T,w,rfl,_,ht,hc,hdv⟩ := hp.lead_coeff (by decide : 0 < 3) hd hn
    (L := 0) (D := vertical (X^j)*ramify 51 Q) (by simp)
  rw [map_mul,border_vertical] at hdv
  exact ⟨T,by
    rw [hd]
    by_cases hn : T = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr ht,
    by rw [hd,hc,hr,← coeff_natDegree,hd],hdv⟩

theorem diagonal (hi : i ≤ 9) (he : j+51 = 3*i+33) :
    v = u*s.coeff i := by
  have hd : (border (ramify 34 P)).natDegree = 34 := a.term.da
  obtain ⟨T,ht,hc,hdv⟩ := a.edge h hn hi he
  rw [← coeff_natDegree,hd] at hc
  rw [hd] at ht
  have h₁ := a.term.coefficient (p := 1) (j := 1) (w := j) (d := i) (e := 1)
    (v := v) (R := T) (by decide) (by omega) (by omega) rfl
    (by omega) (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht))
    (by simpa only [pow_one] using hc) (by simpa only [pow_one] using hdv)
    (a.jet.jet.lower (by omega))
  rw [pow_one,pow_one] at h₁
  apply mul_right_cancel₀ (pow_ne_zero 2 a.term.unit)
  linear_combination -h₁

end Site

namespace Values

variable [CharZero K] (h : Values P Q M) (a : Site P Q f g s u J)
include h a

omit [CharZero K] in
theorem next (hi : i ≤ 8) (he : k+(j+51) = 3*i+33) :
    AtIndex (ramify 34 P) (vertical (X^j)*ramify 51 Q) 34 3 k (M i j) :=
  a.next (h i hi j) le_rfl (by omega) he

omit [CharZero K] in
theorem edge (hi : i ≤ 8) (he : j+51 = 3*i+33) :
    Amplitude (border (ramify 34 P)) (X^j*border (ramify 51 Q)) (M i j) :=
  a.edge (h i hi j) le_rfl (by omega) he

theorem diagonal (hi : i ≤ 8) (he : j+51 = 3*i+33) :
    M i j = u*s.coeff i :=
  a.diagonal (h i hi j) le_rfl (by omega) he

omit [CharZero K] in
theorem below : M 6 1 = 0 := by
  have hq : Bound (inward 1 3) (y K^1*Q) (-52) := by
    simpa using (weight_y K 1).mul a.q
  have hd : (border (ramify 34 P)).natDegree = 34 := a.term.da
  obtain ⟨T,ht,hc,hdv⟩ := (h _ (by decide : 6 ≤ 8) 1).leading
    (by decide) (by decide : 0 < 1) (by decide : 0 < 3) a.p
    (n := 51) (hq.mono (by decide)) rfl (by decide) hd
  have hh : initialCol (y K^1*Q) 1 3 51 = 0 := by
    change border (reindex (inward 1 3) (-51) 1 (y K^1*Q)) = 0
    rw [(hq.mono (by decide : (-52:ℤ) ≤ -51)).border_reindex]
    rw [hq.face_zero (by decide : (-52:ℤ) < -51),map_zero]
  rw [hh,zero_sub,dvd_neg] at hdv
  have hz : T = 0 := by
    by_contra hn
    exact not_lt_of_ge (show 34 ≤ T.natDegree by rw [← hd]; exact natDegree_le_of_dvd hdv hn)
      ((natDegree_lt_iff_degree_lt hn).mpr ht)
  rw [hz,coeff_zero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_right (by
    change (border (ramify 34 P)).coeff 34 ≠ 0
    exact a.term.leadA.trans_ne (pow_ne_zero _ a.term.unit))

end Values

end J2.Seventeen
