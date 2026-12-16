module

public import J2.TwentyThree.Column
public import J2.Poles.Angle

/-! # The three diagonal moments through order ten at the marked root -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Residue GD
open Seventeen (ramify row_le row_entry row_gap weight_y ramify_y Move Moments)

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {M : ℕ → ℕ → K}

theorem Column.moments (h : Column m γ P Q R H J) (hg : 0 < γ) :
    ∃ M, Moments m γ P Q M := by
  have ht (j : ℕ) : ∃ S, Table P (y K^j*Q) S (2*m) (j+3*m) γ := by
    have hy : Level (dir 1 γ) (y K) 1 := by simpa [Level] using bound_y K (dir 1 γ)
    simpa only [one_mul,mul_one,pow_one] using h.table.power_table (by decide : 0 < 1)
      (by have := h.multiple; omega) hg (level_pow hy j)
  choose S hs using ht
  exact ⟨fun i j => entry (S j) i (2*m-1),fun j => ⟨S j,hs j,fun _ => rfl⟩⟩

/-- Only the entries through order ten are used by the local variations. -/
def Values (P Q : Plane K) (M : ℕ → ℕ → K) : Prop :=
  ∀ i : ℕ, i ≤ 10 → ∀ j : ℕ, Value P (y K^j*Q) 46 100 i (M i j)

theorem Marked.value [CharZero K] [IsAlgClosed K] {B S : Plane K}
    (h : Marked m P Q H J) (ht : Piece P (y K^j*Q) B S (2*m) 100)
    (hb : border B = border P) (hi : i ≤ 10) :
    Value P (y K^j*Q) 46 100 i (entry S i (2*m-1)) := by
  have hs : RationalSource P (y K^j*Q) 16 24 2 :=
    ⟨P,1,16,by decide,(pow_one _).symm,rfl,h.source.multiple _⟩
  have hr (z : K) : (border B).rootMultiplicity z = 2*H.rootMultiplicity z := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have hv := ht.select_rational (show (border B).rootMultiplicity 0 = 46 by
    rw [hr,h.root]) (by decide) (by have := h.multiple; omega)
    (by omega : i+2*16 < 100) hs (by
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

namespace Site

variable [CharZero K] {v : K} {N : ℕ} (a : Site P Q f g s u J)
    (h : Value P (y K^j*Q) 46 N i v) (hn : 100 ≤ N)
include a h hn

omit [CharZero K] in
theorem next (hi : i ≤ 10) (he : k+(j+69) = 3*i+45) :
    AtIndex (ramify 46 P) (vertical (X^j)*ramify 69 Q) 46 3 k v := by
  have hq : Bound (inward 1 3) (y K^j*Q) (-((1:ℕ)*↑(j+69:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul a.q
  have hv := h.next (M := 3) (n := j+69) (by decide)
    (by decide : 0 < 1) (by decide : 0 < 3) a.p hq (j := k) (by omega) (by omega)
  have hh : ramify (j+69) (y K^j*Q) = vertical (X^j)*ramify 69 Q := by
    rw [← ramify_y,ramify,Nat.cast_add,neg_add]
    exact (weight_y K j).reindex_mul a.q 1
  simp only [Nat.cast_one,one_mul] at hv
  exact hh ▸ (show AtIndex (ramify 46 P) (ramify (j+69) (y K^j*Q)) 46 3 k v from hv)

omit [CharZero K] in
theorem edge (hi : i ≤ 10) (he : j+69 = 3*i+45) :
    Amplitude (border (ramify 46 P)) (X^j*border (ramify 69 Q)) v := by
  obtain ⟨B,R,hp,hr⟩ := a.next h hn hi (k := 0) (j := j) (by omega)
  have hd : (border (ramify 46 P)).natDegree = 46 := a.term.da
  have hn : border (ramify 46 P) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    contradiction
  obtain ⟨T,w,rfl,_,ht,hc,hdv⟩ := hp.lead_coeff (by decide : 0 < 3) hd hn
    (L := 0) (D := vertical (X^j)*ramify 69 Q) (by simp)
  rw [map_mul,border_vertical] at hdv
  exact ⟨T,by
    rw [hd]
    by_cases hn : T = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr ht,
    by rw [hd,hc,hr,← coeff_natDegree,hd],hdv⟩

theorem diagonal (hi : i ≤ 10) (he : j+69 = 3*i+45) :
    v = u*s.coeff i := by
  have hd : (border (ramify 46 P)).natDegree = 46 := a.term.da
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
theorem next (hi : i ≤ 10) (he : k+(j+69) = 3*i+45) :
    AtIndex (ramify 46 P) (vertical (X^j)*ramify 69 Q) 46 3 k (M i j) :=
  a.next (h i hi j) le_rfl (by omega) he

omit [CharZero K] in
theorem edge (hi : i ≤ 10) (he : j+69 = 3*i+45) :
    Amplitude (border (ramify 46 P)) (X^j*border (ramify 69 Q)) (M i j) :=
  a.edge (h i hi j) le_rfl (by omega) he

theorem diagonal (hi : i ≤ 10) (he : j+69 = 3*i+45) :
    M i j = u*s.coeff i :=
  a.diagonal (h i hi j) le_rfl (by omega) he

omit [CharZero K] in
theorem early (hi : i ≤ 10) (hj : j ≤ 12) (hl : 3*i+45 < j+69) : M i j = 0 := by
  have hw : Bound (inward 1 3) (y K^j*Q) (-((1:ℕ)*↑(j+69:ℕ):ℤ)) := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,neg_add] using
      (weight_y K j).mul a.q
  exact (h i hi j).early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    a.p hw (by omega) (by omega)

end Values

end J2.TwentyThree
