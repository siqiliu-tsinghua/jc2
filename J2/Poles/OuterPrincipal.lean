module

public import J2.Poles.PrincipalPlace
public import J2.Poles.TripleFour
public import J2.Poles.OuterFacePole

/-! # Testing proper exterior splits at a nonconstant highest row -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {w : Weight} {r s D c B k i n l m E : ℕ}
    {f W : Polynomial K} {J : K} {L : ℤ}

/-- A necessary integral pole at a proper split of an exterior corner.
The vertical degree is n times the common divisor of the root orders. -/
def outerSplit (c n : ℕ) : Bool :=
  (List.range (n+1)).any fun b => (List.range (c*b)).any fun a =>
    decide (0 < a ∧ 0 < b ∧ Nat.Coprime a b) && (List.range n).any fun k =>
      decide (0 < k ∧ (b+k ≤ n ∨ b*k ≤ n) ∧ n*a ∣ (c*b-a)*k)

theorem outerSplit_hit (hx : 0 < w 0) (hy : 0 < w 1) (hu : w 1 < w 0*c)
    (ht : Top w P L) (hd : (faceCol w L P).natDegree = m)
    (he : 0 < E) (hm : m = n*E)
    (ho : ∀ t, E ∣ (faceCol w L P).rootMultiplicity t)
    {z : K} (hz : 0 < (faceCol w L P).rootMultiplicity z)
    (hl : (faceCol w L P).rootMultiplicity z < m)
    (hv : (m:ℤ)*w 1 ∣ (w 0*c-w 1)*↑((faceCol w L P).rootMultiplicity z)) :
    outerSplit c n = true := by
  obtain ⟨a,b,d,ha,hb,hd',hco,h₁,h₂⟩ := reduce_pair hy hx
  have hu' : a < c*b := by
    rw [h₁,h₂,mul_assoc,mul_comm (b:ℤ)] at hu
    exact_mod_cast lt_of_mul_lt_mul_left hu hd'.le
  obtain ⟨j,hj⟩ := ho z
  have hj' : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ hz)
  have hn' : j < n := Nat.lt_of_mul_lt_mul_left (by rwa [← hj,mul_comm E,← hm])
  have hg := reduced_gaps (P := P) (A := L) hco hd' h₂ h₁
  have hs : b+j ≤ n ∨ b*j ≤ n := by
    by_cases h : z = 0
    · subst z
      obtain ⟨t,_,hpos,hv⟩ := hg.order_at_zero (ht.faceCol_ne hx.ne') (hl.trans_eq hd.symm)
      have hv' := Nat.mul_le_mul_left b (Nat.le_of_dvd hpos (ho t))
      rw [hd,hj] at hv
      left
      apply Nat.le_of_mul_le_mul_left _ he
      rw [mul_add,mul_comm E b,mul_comm E n,← hm]
      omega
    have hh := (hg.order_bound h).trans_eq hd
    rw [hj,mul_left_comm,hm,mul_comm n] at hh
    exact .inr (Nat.le_of_mul_le_mul_left hh he)
  have hdiv : n*a ∣ (c*b-a)*j := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hu'.le,Nat.cast_mul]
    apply (mul_dvd_mul_iff_left (mul_pos hd' (Int.natCast_pos.mpr he)).ne').mp
    rw [hm,h₁,h₂,hj] at hv
    push_cast at hv
    convert hv using 1 <;> ring
  have hbn := Nat.le_mul_of_pos_right b hj'
  simp only [outerSplit,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨b,by omega,a,hu',⟨ha,hb,hco⟩,j,hn',hj',hs,hdiv⟩

theorem Principal.unsplit (h : Principal r s D c B k (r*D) P Q f W J)
    (he : 0 < r*D) (hc : 0 < c) (hk : 0 < k) (hl : k < B) (hd : r*D < c*(r*B))
    (hE : 0 < E) (hm : r*B = n*E)
    (ho : ∀ j : ℕ, (↑(r*D:ℕ):ℤ) ∣ ↑(s*D:ℕ)*(j:ℤ) → (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*j → E ∣ j)
    (htest : outerSplit c n = false) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P (r*D) (r*B)) : ∃ z : K, PureCorner w P (r*D) (r*B) z := by
  have hv : idx (r*D) (r*B) ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    change entry P (r*D) (r*B) ≠ 0
    rw [← slice_coeff,← h.top,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.poly.nonzero
  let L := wt w (idx (r*D) (r*B))
  let g := faceCol w L P
  have hL : L = ↑(r*D:ℕ)*w 0+↑(r*B:ℕ)*w 1 := wt_idx _ _ _
  have ht : Top w P L := top_of_mem hp hv rfl
  have hg := ht.faceCol_ne hx.ne'
  have hf : g.natDegree = r*B := by
    have lo := ht.faceCol_order hx.ne' hv rfl
    rw [idx_right] at lo
    obtain ⟨d,hD,_,hY⟩ := ht.faceCol_term hx.ne'
    have hh := h.poly.height d hD
    rw [wt_axis,hY] at hh
    unfold g; omega
  have h₀ := Int.natCast_pos.mpr h.pos
  have h₁ : w 0*↑(r*D:ℕ) < L := by rw [hL,mul_comm]; exact lt_add_of_pos_right _ (mul_pos h₀ hy)
  have h₂ : (w 1-w 0*c)*g.natDegree < L-w 0*↑(r*D:ℕ) := by
    rw [hf,hL]
    linear_combination mul_pos (mul_pos hx (Int.natCast_pos.mpr hc)) h₀
  have h₃ : (↑((r+s)*D-c:ℕ):ℤ) = ↑(r*D:ℕ)+↑(s*D:ℕ)-(c:ℤ) := by
    rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]
  have hu := (h.tall he hc hk hl hd).outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn h₃ h.equation
  have horders (a : K) : E ∣ g.rootMultiplicity a := by
    obtain ⟨h₁,h₂⟩ := hu.2 hy hx.ne' h₁ ht a
    exact ho _ h₁ h₂
  by_contra! hn
  have hlt (a : K) : g.rootMultiplicity a < r*B := lt_of_le_of_ne
    ((order_le_degree _ a).trans_eq hf) (fun he => hn a (full_multiplicity hg hf he))
  obtain ⟨h₄,z,hz,hv⟩ := outer_face_pole_of_bound h.equation h.jn (c := c)
    (by rw [Nat.sub_add_cancel h.bound,add_mul]) hx h₁ h₂ ht (h.pos.trans_eq hf.symm)
    (fun t => ((hlt t).trans_eq hf.symm).ne)
  rw [show L-w 0*↑(r*D:ℕ) = ↑(r*B:ℕ)*w 1 by rw [hL]; ring] at hv
  have hh := outerSplit_hit hx hy h₄ ht hf hE hm horders hz (hlt _) hv
  simp [htest] at hh

end J2.Poles
