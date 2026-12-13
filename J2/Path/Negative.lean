module

public import J2.Path.Segment

/-! # Negative clocks at every light vertex, including interior ones -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {r s g M B p q u v l : ℕ}

theorem Segment.negative (h : Segment P r M B p q u v l) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hl : M < B) :
    ∃ H w, Opposite.Edge (flip P) (flip Q) H r s B M u v w 0 ∧
      (row H).rootMultiplicity 0 = p := by
  obtain ⟨w,hw,he⟩ := weight h.toRising hk hd
  have hs := slope h.toRising hk hd hl h.primitive
  obtain ⟨H,α,β,hn,hh,ht,hx,hα,hβ,hf,hq,hg⟩ := h.toRising.mother hk hd
  have hz := h.row_order hd.left_pos hh hn hα hf
  have hp := h.top
  rw [← he] at hp hq hf hg hh
  rw [← Nat.cast_mul] at hp hf hq hg
  obtain ⟨hp',hf'⟩ := flip_top hp
  obtain ⟨hq',hg'⟩ := flip_top hq
  have hi : shift (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [shift]
  refine ⟨H,w,⟨h.up',hs,h.primitive,hw,he,hh,hx,hz.trans_lt h.left,
    by rw [hi]; exact hp',by rw [hi]; exact hq',α,β,hα,hβ,?_,?_⟩,hz⟩
  · rw [hi,AlgHom.id_apply,hf',hf,Opposite.flip,map_mul,map_pow,subst_C]
  · rw [hi,AlgHom.id_apply,hg',hg,Opposite.flip,map_mul,map_pow,subst_C]

omit [CharZero K] [IsAlgClosed K] in
theorem reduced_gap_of_weight {w : ℕ} (he : (w:ℤ) = (u:ℤ)*B-v*M)
    (hw : 0 < w) (hl : w+M < B) : M+2*B.gcd M ≤ B := by
  have hg : B.gcd M ∣ w := by
    have hh : w+v*M = u*B := by exact_mod_cast eq_sub_iff_add_eq.mp he
    rw [show w = u*B-v*M by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left B M) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right B M) _)
  have hd := Nat.dvd_sub (Nat.gcd_dvd_left B M) (dvd_add hg (Nat.gcd_dvd_right B M))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
  have := Nat.le_of_dvd hw hg
  omega

theorem Segment.negative_data (h : Segment P r M B p q u v l) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hl : M < B) :
    let w := u*B-v*M
    v > u ∧ u ≤ w ∧ w+M < B ∧ M+2*B.gcd M ≤ B ∧ p < q ∧
      (w ∣ q-p ∨ ∃ i ≤ l, 0 < i ∧ w ∣ (v-u)*i) := by
  obtain ⟨H,w,e,hz⟩ := h.negative hk hd hl
  have hh : Keller (flip P) (flip Q) := Keller.id.swap.comp hk.keller
  have he : w+v*M = u*B := by exact_mod_cast eq_sub_iff_add_eq.mp e.weight
  have ht : w+v*p = u*q := by
    exact_mod_cast eq_sub_iff_add_eq.mp (e.weight.trans h.level.symm)
  have hw := e.upper hh hd.left_pos
  have hp := e.wp
  have hv := e.slope
  have hlt := Nat.mul_le_mul_right p hv.le
  have hq : p < q := Nat.lt_of_mul_lt_mul_left (show u*p < u*q by omega)
  dsimp only
  rw [show u*B-v*M = w by omega]
  refine ⟨hv,e.lower,hw,reduced_gap_of_weight e.weight hp hw,hq,?_⟩
  rcases e.alternatives hh hd.left_pos with ⟨a,ha,ho,hdv⟩|⟨d,hdv,hdiv⟩
  · have hi := (e.gaps.mass e.ne ha).trans_eq e.degree
    rw [hz,h.width] at hi
    exact Or.inr ⟨_,Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hi) h.up',ho,hdv⟩
  left
  rw [hz,Nat.sub_mul] at hdv
  obtain ⟨d',hd'⟩ := hdiv
  refine ⟨d',Nat.mul_left_cancel h.up' ?_⟩
  rw [Nat.mul_sub,mul_left_comm u w,← hd',Nat.mul_add w,Nat.mul_one]
  omega

end J2
