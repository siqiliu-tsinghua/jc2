module

public import J2.ThreeEightyNine.EightCapacity
import J2.Poles.NextDiagonal
import J2.Poles.OuterFacePole
import J2.Poles.CappedMoment

/-! # The horizontal bound after the first exterior split -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

private theorem numeric {a b k l r : ℕ} (hcase :
    (l = 18 ∧ k = 30) ∨ (l = 24 ∧ k = 18) ∨ (l = 12 ∧ k = 6))
    (ha : 0 < a) (hb : 2*a < b) (hr : 0 < r) (hm : 6 ∣ r)
    (hl : r+6*b ≤ k ∨ b*r ≤ k)
    (hd : (b:ℤ)*l+a*k-b*6 ∣ (b*2-(a:ℤ))*r) : False := by
  have hu : b ≤ 5 := by
    have := Nat.mul_le_mul_left b (Nat.le_of_dvd hr hm)
    omega
  have hv : r < 30 := by
    have := Nat.mul_le_mul_right r (show 3 ≤ b by omega)
    omega
  obtain ⟨t,rfl⟩ := hm
  have test : ∀ x : Fin 3, ∀ y : Fin 6, ∀ u : Fin 5, 0 < x.val → 2*x.val < y.val →
      0 < u.val → ∀ v : Fin 2,
      let l := if v.val = 0 then 18 else 24
      let k := if v.val = 0 then 30 else 18
      6*u.val+6*y.val ≤ k ∨ y.val*(6*u.val) ≤ k →
      ¬ ((y.val:ℤ)*l+x.val*k-y.val*6 ∣ (y.val*2-(x.val:ℤ))*↑(6*u.val:ℕ)) := by
    decide +kernel
  have h := test ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨t,by omega⟩ ha hb (by simp; omega)
  rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h 0 hl hd
  · exact h 1 hl hd
  have := Nat.mul_le_mul_right (6*t) (show 3 ≤ b by omega)
  omega

theorem horizontal (g : Three P Q R T f J p n) : Bound (axis 0) P ↑(6*n) := by
  by_contra hn
  have s := g.split
  have hp := s.pos
  let k := (faceCol (dir p 1) 66 P).rootMultiplicity 0
  let l := 6*n
  have ho : k + 6*(p*n) = 66 := s.order
  have he : l*p+k = 66 := by unfold l; rw [mul_assoc,mul_comm n p]; omega
  have hcase : (l = 18 ∧ k = 30) ∨ (l = 24 ∧ k = 18) ∨ (l = 12 ∧ k = 6) := by
    unfold l
    rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
  have o := g.toBoard.orders.2
  have ht₀ : Top (dir p 1) P 66 := top_of_mem
    (by simpa [Level] using s.level) o.vertex (by simp [wt_idx])
  obtain ⟨v,L,hy,hx,hL,ht,hd,ho'⟩ :=
    next_from_integral (m:=66) hp ht₀ (k:=k) rfl he hn
  have hv : 2*v 1 < v 0 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (2:ℤ) ≤ p by have := g.remaining; omega) hy.le) hx
  have hx' : 0 < v 0 := by omega
  have hL' : v 0*(6:ℤ) < L := by
    rcases hcase with ⟨hl,hk⟩|⟨hl,hk⟩|⟨hl,hk⟩ <;> rw [hl,hk] at hL <;> omega
  obtain ⟨a,b,d,ha,hb,hpos,hco,h₁,h₂⟩ := reduce_pair hy hx'
  have hlt : 2*a < b := by
    rw [h₁,h₂,mul_left_comm] at hv
    exact_mod_cast lt_of_mul_lt_mul_left hv hpos.le
  have hg := reduced_gaps (P:=P) (A:=L) hco hpos h₂ h₁
  have hf := ht.faceCol_ne hx'.ne'
  have hm (z : K) := o.orders hy hx'.ne' hL' ht z
  obtain ⟨z,hz,hdiv⟩ := outer_face_pole (c:=2) g.equation g.jn rfl hx'
    (by norm_num; omega) hL' ht (by omega) (by
      intro z
      by_cases heq : z = 0
      · subst z; omega
      have := (Nat.mul_le_mul_right _ (show 2 ≤ b by omega)).trans (hg.order_bound heq)
      omega)
  apply numeric hcase ha hlt hz (hm z)
  · by_cases heq : z = 0
    · subst z
      obtain ⟨x,_,hr,hh⟩ := hg.order_at_zero hf (by omega)
      have := Nat.mul_le_mul_left b (Nat.le_of_dvd hr (hm x))
      omega
    exact .inr ((hg.order_bound heq).trans_eq hd)
  apply (mul_dvd_mul_iff_left hpos.ne').mp
  rw [hL,h₁,h₂] at hdiv ⊢
  push_cast at hdiv
  convert hdiv using 1 <;> ring

theorem inward_zero (g : Three P Q R T f J p n) {k : ℕ} (hk : k+6*(p*n) = 66) :
    Bound (inward 1 1) (reindex (dir p 1) 66 1 P) (-(k:ℤ)) := by
  exact capped_inward (E:=6*n) g.horizontal g.split.level (by rw [mul_left_comm]; exact hk)

end Three

end J2.ThreeEightyNine.Eights
