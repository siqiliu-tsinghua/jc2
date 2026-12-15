module

public import J2.Eighteen.Input
public import J2.TwoForty.Fifteen.Tilt

/-! # Transporting the exposed vertex through the affine tilt -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r p i e k : ℕ} {z : K}
 {j d : ℕ} {t : Coords K}
open Discriminant

theorem Sector.tilt (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (t : Coords K) :
    Bound (mixed 3 1) (t.tilt (rev d F)) (↑(p*e:ℕ)) := by
  have hq := hf.reverse_slope h.deep
  rw [show (3:ℤ)*1-4 = -1 by decide,show 3*(d:ℤ)+ -((72-p)*(e:ℤ)) = ↑(p*e:ℕ) by
    rw [hd]; push_cast; ring] at hq
  refine hq.subst (t.first_bound _ _ (by decide) (by decide) (by decide)) ?_
  exact ((bound_x K _).C_mul (-t.a)).mono (by decide)

theorem Sector.tilt_side (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (t : Coords K) :
    Bound (dir (-(r:ℤ)) (3*r+1)) (t.tilt (rev d F)) (↑(6*e:ℕ)) ∧
      entry (t.tilt (rev d F)) (e*(18-(3*r+1)*p)) ((6-r*p)*e) ≠ 0 := by
  have hr := h.allowed
  have hp : Bound (dir (3*r+1) (-(r:ℤ))) (rev d F) (↑(6*e:ℕ)) := by
    have ht := hf.reverse_slope h.side
    push_cast at ht ⊢
    rw [show ((3:ℤ)*r+1)*1-(4*r+1) = -r by ring,hd] at ht
    rw [rev,hd]
    push_cast at ht ⊢
    convert ht using 1
    ring
  obtain ⟨hb,he⟩ := TwoForty.Fifteen.tilted (i := e*(18-(3*r+1)*p)) (j := (6-r*p)*e) t hp
    (by rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  refine ⟨hb,?_⟩
  rw [he,rev,hf.reindex_entry (i := (4*r+1)*p*e) (by rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an))) h.joint

theorem Sector.finish_side (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (t : Coords K) :
    Bound (dir (-(r:ℤ)) 1) (trans t (p*e) d F) (↑((6-r*p)*e:ℕ)) ∧
      entry (trans t (p*e) d F) 0 ((6-r*p)*e) ≠ 0 := by
  have hr := h.allowed
  obtain ⟨hp,hm⟩ := h.tilt_side hf hd t
  have hu := h.tilt hf hd t
  refine ⟨?_,?_⟩
  · have hb : Bound (dir (-(r:ℤ)) 1) (reindex (mixed 3 1) (↑(p*e:ℕ)) 1 (t.tilt (rev d F))) (↑((6-r*p)*e:ℕ)) := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := reindex_hit hv
      have hn := hp w hw
      rw [wt_dir] at hn
      rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu w hw)),wt_mixed]
      rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    exact hb.subst (bound_x _ _)
      (((bound_y K _).add (((bound_x K _).C_mul t.u).mono (by simp))).sub
        ((((bound_x K _).pow 2).C_mul t.L).mono (by simp; omega)))
  · have he : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> rfl
    rw [he] at hu
    rw [entry,← border_coeff,Discriminant.trans,Coords.finish,border_subst,t.last0,Polynomial.comp_X,
      border_coeff,← entry,he,hu.dir_entry (i := e*(18-(3*r+1)*p)) (by decide)
        (by rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)]
    exact hm

theorem Sector.top (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (ht : entry F 0 (18*e) ≠ 0) : Top (axis 0) (rev d F) (↑(6*e:ℕ)) := by
  apply top_of_mem (m := idx (6*e) (18*e))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := reindex_hit hv
    have hr := h.allowed
    have hu := h.side w hw
    rw [wt_inward] at hu
    rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hf w hw)),wt_dir]
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · rw [mem_support_iff,← entry,rev,hf.reindex_entry (i := 0) (by omega)]
    exact ht
  · rw [wt_axis,idx_left]

open Moment

theorem Sector.box (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (ht : entry F 0 (18*e) ≠ 0) (hp : Bound (mixed 4 1) P d) (he : F = t.pulled d P) :
    Box (trans t (p*e) d F) (p*e) (6*e) ∧ entry (trans t (p*e) d F) (p*e) (6*e) ≠ 0 := by
  have hu := h.tilt hf hd t
  have hx := h.top hf hd ht
  have hv := (t.tilt_top hx).bound
  obtain ⟨b,hb⟩ := t.V0
  have hr := t.returns hp he hf hu
  refine ⟨⟨hr.bound t.W0 hb,?_⟩,?_⟩
  · exact (reindex_y (w := mixed 3 1) (↑(p*e:ℕ):ℤ) hv).subst (bound_x _ _)
      (((bound_y K _).add (((bound_x K _).C_mul t.u).mono (by decide))).sub
        ((((bound_x K _).pow 2).C_mul t.L).mono (by decide)))
  have hδ : (18-p)*e+p*e = 18*e := by
    rcases h.allowed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rw [Discriminant.trans,finish_entry hu hv (m := (18-p)*e) (by omega),tilt_entry _ hx.bound,
    hδ,rev,hf.reindex_entry (i := 0) (by omega)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an))) ht

structure Slab (r p e : ℕ) (P : Plane K) : Prop where
  box : Box P (p*e) (6*e)
  side : Bound (dir (-(r:ℤ)) 1) P (↑((6-r*p)*e:ℕ))
  low : entry P 0 ((6-r*p)*e) ≠ 0
  high : entry P (p*e) (6*e) ≠ 0

theorem Sector.slab (h : Sector r p e F) (hf : Bound (dir 1 1) F d) (hd : d = 24*e)
    (ht : entry F 0 (18*e) ≠ 0) (hp : Bound (mixed 4 1) P d) (he : F = t.pulled d P) :
    Slab r p e (trans t (p*e) d F) := by
  obtain ⟨hb,hn⟩ := h.box hf hd ht hp he
  obtain ⟨hs,hl⟩ := h.finish_side hf hd t
  exact ⟨hb,hs,hl,hn⟩

/-- The zero orbit on the 5/4 edge leaves the bottom coefficient at
(46,0) on the 4/3 edge. It gives a double root in the returned column. -/
theorem Sector.bottom (h : Sector 1 3 2 F) (hf : Bound (dir 1 1) F 48)
    (hn : entry F 46 0 ≠ 0) (t : Coords K) :
    entry (trans t 6 48 F) 0 2 ≠ 0 := by
  let v := dir 3 (-1)
  let w := dir (-1) 3
  have hp : Bound v (rev 48 F) 6 := by
    have hr := hf.reverse_slope h.deep
    norm_num at hr
    exact hr
  have h₁ := t.first_bound w (v 0) (by decide) (by decide) (by decide)
  have h₂ : Bound w t.second (v 1) := (bound_x K _).C_mul _
  have hx : face w (v 0) t.first = C t.t*y K := by
    rw [Coords.first,map_add,map_add,(bound_x _ _).face_zero (by decide),
      (bound_C _ _).face_zero (by decide),face_C_mul,zero_add,add_zero]
    exact congrArg _ (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same
  have hy : face w (v 1) t.second = t.second :=
    ((isWeightedHomogeneous_X K w 0).C_mul _).weightedHomogeneousComponent_same
  have hu : Bound w (t.tilt (rev 48 F)) 6 := hp.subst h₁ h₂
  have ht : wt w (idx 0 2) = 6 := by unfold w; rw [wt_dir,idx_left,idx_right]; decide
  have hv : wt v (idx 2 0) = 6 := by unfold v; rw [wt_dir,idx_left,idx_right]; decide
  have he : mixed 3 1 = w := by funext i; fin_cases i <;> rfl
  unfold w at he hu
  rw [entry,← border_coeff,Discriminant.trans,Coords.finish,border_subst,t.last0,Polynomial.comp_X,
    border_coeff,← entry,he,show (↑(6:ℕ):ℤ) = 6 by decide,
    hu.dir_entry (i := 0) (by decide) (by decide),
    Coords.tilt,← entry_face ht,hp.face_subst h₁ h₂,hx,hy,Coords.second,swap_coeff,entry_face hv,
    rev,show (↑(48:ℕ):ℤ) = 48 by decide,hf.reindex_entry (i := 46) (by decide)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an))) hn

end J2.Eighteen
