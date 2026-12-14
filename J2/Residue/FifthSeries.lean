module

public import J2.Residue.Fifth
public import J2.Cover.Full
public import J2.Path.Witness

/-! # Transport of the fifth-order bound to the original positive face -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z : K} {g r s M b u v D c k p F e i N : ℕ} {t : ℤ}

/-- On the actual positive cover, the first moment is zero above the
reverse bound. The characters retained here identify conjugate residues. -/
theorem fifth_series (h : Branch P Q H z g r s M b u v D c k)
    (hh : Horizontal P Q T r s (3*b) b)
    (hs : ∀ a : K, a ≠ 0 → 2*(row T).rootMultiplicity a < b)
    {δ : K} (hw : Bound (dir 1 (-2)) (center δ Q) (↑(s*b:ℕ)))
    (a : K) (hp : 0 < p) (hg : ∀ d, Bound (mixed u v) (cubicWeight a δ d) t)
    (ht : t+p*↑(r*D:ℕ) = F) (he : F+u = s*D+e) (hi : i < N) (hi' : e < v*3+i) :
    ∃ (U V B W : Plane K) (J d : K),
      Poles.Face r s D c b U V (GD.unitLeading (col H)) J ∧
      Piece V (reindex (mixed u v) t 1 (cubicWeight a δ d)*U^p) B W (s*b) N ∧
      border B = border V ∧ entry W i (s*b-1) = 0 ∧
      Cover.Character u v (s*D) V ∧
      Cover.Character u v F (reindex (mixed u v) t 1 (cubicWeight a δ d)*U^p) := by
  obtain ⟨d,L,R,hr,hl,⟨l,hdiv⟩,hd⟩ := fifth hh hs hw a hp
  obtain ⟨α,β,J,hα,hβ,hf⟩ := Cover.face_coordinates h
  have hm := Nat.mul_pos hh.data.right_pos hh.pos
  have h₁ : (slice (C β*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (s*b)).eval 0 = 1 := by
    rw [slice_border,hf.second,← (show ((GD.unitLeading (col H))^s).natDegree = s*b by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,(hf.monic.pow s).leadingCoeff]
  have h₂ : Bound (mixed u v) (cubicWeight a δ d*P^p) F :=
    ht ▸ (hg d).mul (h.leading_left.bound.pow p)
  obtain ⟨B,W,hW,hB,hx⟩ := hr.cover (hh.minimal.horizontal_right hh.right) hm h.edge.pos
    h.leading_right.bound h₂ hβ (pow_ne_zero p hα) he (by omega : 0 < N) (h₁.trans_ne one_ne_zero)
  rw [h₁,map_one,one_mul] at hB
  have h₃ := Cover.from_mixed h.edge.pos h₂ (α^p)
  have h₄ : C (α^p)*reindex (mixed u v) F 1 (cubicWeight a δ d*P^p) =
      reindex (mixed u v) t 1 (cubicWeight a δ d)*
        (C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)^p := by
    rw [← ht,(hg d).reindex_mul (h.leading_left.bound.pow p),h.leading_left.bound.reindex_pow,
      mul_pow,map_pow,mul_left_comm]
  rw [h₄] at h₃ hW
  refine ⟨_,_,B,W,J,d,hf,hW,hB.symm,?_,Cover.from_mixed h.edge.pos h.leading_right.bound β,h₃⟩
  rw [← slice_coeff]
  exact hx.vanish (mul_ne_zero hl hh.right_orders.1) hdiv h.edge.pos hi hd hi'

theorem fifth_input {path : Sieve.Route}
    (h : Routed P Q H z r s (3*b) b M b u v D c k path)
    (hl : 3*b < path.endpoint+b)
    (hr : (Opposite.marks (3*b) b path.step 1).all (fun m => 2*m.p ≤ m.k) = true)
    (ht : ∀ i : Fin (3*b-path.endpoint+1), Sieve.lowerOK i.val b = true →
      D ∣ c*i.val → 2*i.val < b) :
    ∃ T δ, Horizontal P Q T r s (3*b) b ∧
      (∀ a : K, a ≠ 0 → 2*(row T).rootMultiplicity a < b) ∧
      Bound (dir 1 (-2)) (center δ Q) (↑(s*b:ℕ)) := by
  obtain ⟨T,hh⟩ := h.centered.toNormal.horizontal_data
  obtain ⟨_,δ,_,_,_,_,he,_,hm⟩ := h.reverse
  refine ⟨T,δ,hh,?_,square_bound he (h.minimal.horizontal_right hh.right).bound
    (of_decide_eq_true (List.all_eq_true.mp hr _ hm))⟩
  intro a ha
  have ho := Cover.two_orders hh.ne ha
  rw [hh.degree,hh.order_zero h.centered] at ho
  obtain ⟨α,_,hα,_,hp,_⟩ := hh.powers
  have hd := h.toBranch.step_root (hh.minimal.horizontal hh.left) hα hp hh.ne a
  have he' : (row T).rootMultiplicity a < 3*b-path.endpoint+1 := by omega
  exact ht ⟨(row T).rootMultiplicity a,he'⟩ (hh.at_light (by omega)) hd

end J2.Residue
