module

public import J2.OneFortyFour.Five
public import J2.TwoRoots.Input

/-! # The two lower support lines of the remaining fractional branch -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneFortyFour
open Residue TwoRoots

variable {K : Type*} [Field K] {P Q R H F : Plane K} {J z : K} {e i : ℕ}

structure Lower (e : ℕ) (P : Plane K) : Prop where
  fourth : Bound (inward 5 4) P (-45*e)
  third : Bound (inward 4 3) P (-35*e)
  start : entry P 0 (9*e) ≠ 0
  middle : entry P (5*e) (5*e) ≠ 0

theorem lower_of (hp : Bound (inward 5 4) P (-45*e)) (hs : Starts P (9*e))
    (ht : Starts (initialPlane P 5 4 (9*e)) (5*e))
    (hb : Bound (inward 1 3) (initialPlane P 5 4 (9*e)) (-(5*(e:ℤ)))) : Lower e P := by
  have he : (-45:ℤ)*e = -((↑(5:ℕ):ℤ)*↑(9*e:ℕ)) := by push_cast; ring
  rw [he] at hp
  refine ⟨he.symm ▸ hp,?_,mem_support_iff.mp hs.mem,?_⟩
  · intro m hm
    have hh := hp _ hm
    let j := (-((↑(5:ℕ):ℤ)*↑(9*e:ℕ))-wt (inward 5 4) m).toNat
    have h₁ : (j:ℤ) = -((↑(5:ℕ):ℤ)*↑(9*e:ℕ))-wt (inward 5 4) m :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hh)
    have h₂ : entry (initialPlane P 5 4 (9*e)) j (m 1) = entry P (m 0) (m 1) := by
      apply Bound.dir_entry hp (by decide)
      rw [h₁,wt_inward]; omega
    rw [entry,entry,idx_eta] at h₂
    have hh' := hb _ (mem_support_iff.mpr (h₂.trans_ne (mem_support_iff.mp hm)))
    rw [wt_inward,idx_left,idx_right] at hh'
    rw [wt_inward] at h₁ ⊢
    omega
  · have hh : entry (initialPlane P 5 4 (9*e)) 0 (5*e) = entry P (5*e) (5*e) := by
      apply Bound.dir_entry hp (by decide)
      omega
    exact hh.symm.trans_ne (mem_support_iff.mp ht.mem)

theorem Lower.step (h : Lower e P) (hi : 1 < i) (z : K) :
    Lower e (subst (x K) (shiftY i z) P) := by
  have hx := bound_x K (inward 5 4)
  have hy := bound_shiftY (n := i) (w := inward 5 4)
    (by rw [inward_zero,inward_one]; omega) z
  refine ⟨h.fourth.subst hx hy,h.third.subst (bound_x _ _)
    (bound_shiftY (by rw [inward_zero,inward_one]; omega) z),?_,?_⟩
  · rw [entry,← border_coeff,
      border_subst,show border (shiftY i z) = Polynomial.X by simp [shiftY,show i ≠ 0 by omega],
      Polynomial.comp_X,border_coeff]
    exact h.start
  · have ht : wt (inward 5 4) (idx (5*e) (5*e)) = -45*e := by
      rw [wt_inward,idx_left,idx_right]; omega
    have hf : face (inward 5 4) (inward 5 4 1) (shiftY i z) = y K := by
      rw [shiftY,map_add,(isWeightedHomogeneous_X K (inward 5 4) 1).weightedHomogeneousComponent_same,
        ((hx.pow i).C_mul z).face_zero (by simp; omega : (i:ℤ)*inward 5 4 0 < inward 5 4 1),
        add_zero]
    rw [← entry_face ht,h.fourth.face_subst hx hy,hf,
      (isWeightedHomogeneous_X K (inward 5 4) 0).weightedHomogeneousComponent_same,subst_id,
      entry_face ht]
    exact h.middle

variable [CharZero K] [IsAlgClosed K]

theorem Fractional.lower (h : Fractional P Q H) (g : Stage P Q R J) :
    Lower 2 P ∧ Lower 3 Q := by
  have hc := h.chart g.chart
  have ht := Poles.five hc
  exact ⟨lower_of h.tie.first g.first hc.first ht.first,
    lower_of h.tie.second g.second hc.second ht.second⟩

structure Zone (e : ℕ) (F : Plane K) : Prop extends Lower e F where
  high : Bound (dir 1 1) F (↑(12*e:ℕ))

theorem input (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) :
    ∃ (s : Coords K) (P₀ Q₀ F G : Plane K) (J : K),
      Bound (mixed 4 1) P₀ 24 ∧ Bound (mixed 4 1) Q₀ 36 ∧ J ≠ 0 ∧
      F = s.pulled 24 P₀ ∧ G = s.pulled 36 Q₀ ∧ Zone 2 F ∧ Zone 3 G ∧
      jac (rev 24 F) (rev 36 G) = C J*x K^1 := by
  obtain ⟨P₀,Q₀,U,V,S,H,J,hp,hq,hm,g,t,hH,h₀⟩ := from36 h
  have hf : Fractional U V H := ⟨t,hH,h₀⟩
  obtain ⟨F,G,R,s,⟨⟨p,hn,he,hg⟩,hF,hG⟩,hu,hv⟩ := g.lower (hf.nonzero g)
    (fun A B => Moved (reindex (mixed 4 1) 24 1 P₀) (reindex (mixed 4 1) 36 1 Q₀) A B ∧
      Lower 2 A ∧ Lower 3 B)
    ⟨hm,hf.lower g⟩ (fun a hi _ ⟨m,u,v⟩ =>
      ⟨m.shift a (by omega),u.step hi a,v.step hi a⟩)
  obtain ⟨w,hw⟩ := Coords.choose p hn
  rw [hw] at he hg
  simp only [Level,dir_one,mul_one] at hu hv
  exact ⟨w,P₀,Q₀,F,G,J,hp,hq,s.jn,he,hg,⟨hF,hu⟩,⟨hG,hv⟩,
    reverse_source hu hv s.eqn (by decide)⟩

end J2.OneFortyFour
