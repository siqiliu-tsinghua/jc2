module

public import J2.TwoForty.Fifteen.Input

/-! # Transporting the exposed vertex through the affine tilt -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r i e k : ℕ} {z : K}
 {j d : ℕ} {t : Coords K}
open Discriminant

theorem tilted (t : Coords K) (h : Bound (dir (3*r+1) (-(r:ℤ))) P k)
    (he : (i:ℤ)*(-r)+j*(3*r+1) = k) :
    Bound (dir (-(r:ℤ)) (3*r+1)) (t.tilt P) k ∧
    entry (t.tilt P) i j = t.t^j*(-t.a)^i*entry P j i := by
  let v := dir (3*r+1) (-(r:ℤ))
  let w := dir (-(r:ℤ)) (3*r+1)
  have h₁ := t.first_bound w (v 0) (by simp [v,w];omega) (by simp [v,w]) (by simp [v];omega)
  have h₂ : Bound w t.second (v 1) := (bound_x K _).C_mul _
  have hx : face w (v 0) t.first = C t.t*y K := by
    rw [Coords.first,map_add,map_add,(bound_x _ _).face_zero (by simp [w,v];omega),
      (bound_C _ _).face_zero (by simp [v];omega),face_C_mul,zero_add,add_zero]
    exact congrArg _ (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same
  have hy : face w (v 1) t.second = t.second :=
    ((isWeightedHomogeneous_X K w 0).C_mul _).weightedHomogeneousComponent_same
  refine ⟨h.subst h₁ h₂,?_⟩
  rw [Coords.tilt,← entry_face (w := w) (a := k)
    (by rw [wt_dir,idx_left,idx_right]; exact he),h.face_subst h₁ h₂,
    hx,hy,Coords.second,swap_coeff,entry_face (by rw [wt_dir,idx_left,idx_right,add_comm];exact he)]

theorem Sector.tilt (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (t : Coords K) :
    Bound (mixed 3 1) (t.tilt (rev d F)) e := by
  have hq := hf.reverse_slope h.deep
  rw [show (3:ℤ)*1-4 = -1 by decide,show 3*(d:ℤ)+ -(59*e) = e by omega] at hq
  refine hq.subst (t.first_bound _ _ (by decide) (by decide) (by decide)) ?_
  exact ((bound_x K _).C_mul (-t.a)).mono (by decide)

theorem Sector.tilt_side (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (t : Coords K) :
    Bound (dir (-(r:ℤ)) (3*r+1)) (t.tilt (rev d F)) (↑(5*e:ℕ)) ∧
      entry (t.tilt (rev d F)) (e*(14-3*r)) ((5-r)*e) ≠ 0 := by
  have hr := h.allowed
  have hp : Bound (dir (3*r+1) (-(r:ℤ))) (rev d F) (↑(5*e:ℕ)) := by
    have ht := hf.reverse_slope h.side
    push_cast at ht ⊢
    rw [show ((3:ℤ)*r+1)*1-(4*r+1) = -r by ring,hd] at ht
    rw [rev,hd]
    push_cast at ht ⊢
    convert ht using 1
    ring
  obtain ⟨hb,he⟩ := tilted (i := e*(14-3*r)) (j := (5-r)*e) t hp
    (by rcases hr with rfl|rfl|rfl <;> omega)
  refine ⟨hb,?_⟩
  rw [he,rev,hf.reindex_entry (i := (4*r+1)*e) (by rcases hr with rfl|rfl|rfl <;> omega)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an))) h.joint

theorem Sector.finish_side (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (t : Coords K) :
    Bound (dir (-(r:ℤ)) 1) (trans t e d F) (↑((5-r)*e:ℕ)) ∧
      entry (trans t e d F) 0 ((5-r)*e) ≠ 0 := by
  have hr := h.allowed
  obtain ⟨hp,hm⟩ := h.tilt_side hf hd t
  have hu := h.tilt hf hd t
  refine ⟨?_,?_⟩
  · have hb : Bound (dir (-(r:ℤ)) 1) (reindex (mixed 3 1) e 1 (t.tilt (rev d F))) (↑((5-r)*e:ℕ)) := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := reindex_hit hv
      have hn := hp w hw
      rw [wt_dir] at hn
      rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu w hw)),wt_mixed]
      rcases hr with rfl|rfl|rfl <;> omega
    exact hb.subst (bound_x _ _)
      (((bound_y K _).add (((bound_x K _).C_mul t.u).mono (by simp))).sub
        ((((bound_x K _).pow 2).C_mul t.L).mono (by simp; omega)))
  · have he : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> rfl
    rw [he] at hu
    rw [entry,← border_coeff,Discriminant.trans,Coords.finish,border_subst,t.last0,Polynomial.comp_X,
      border_coeff,← entry,he,hu.dir_entry (i := e*(14-3*r)) (by decide)
        (by rcases hr with rfl|rfl|rfl <;> omega)]
    exact hm

theorem Sector.top (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (ht : entry F 0 (15*e) ≠ 0) : Top (axis 0) (rev d F) (↑(5*e:ℕ)) := by
  apply top_of_mem (m := idx (5*e) (15*e))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := reindex_hit hv
    have hr := h.allowed
    have hu := h.side w hw
    rw [wt_inward] at hu
    rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hf w hw)),wt_dir]
    rcases hr with rfl|rfl|rfl <;> omega
  · rw [mem_support_iff,← entry,rev,hf.reindex_entry (i := 0) (by omega)]
    exact ht
  · rw [wt_axis,idx_left]

open Moment

theorem Sector.box (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (ht : entry F 0 (15*e) ≠ 0) (hp : Bound (mixed 4 1) P d) (he : F = t.pulled d P) :
    Box (trans t e d F) e (5*e) ∧ entry (trans t e d F) e (5*e) ≠ 0 := by
  have hu := h.tilt hf hd t
  have hx := h.top hf hd ht
  have hv := (t.tilt_top hx).bound
  obtain ⟨b,hb⟩ := t.V0
  have hr := t.returns hp he hf hu
  refine ⟨⟨hr.bound t.W0 hb,?_⟩,?_⟩
  · exact (reindex_y (w := mixed 3 1) (e:ℤ) hv).subst (bound_x _ _)
      (((bound_y K _).add (((bound_x K _).C_mul t.u).mono (by decide))).sub
        ((((bound_x K _).pow 2).C_mul t.L).mono (by decide)))
  rw [Discriminant.trans,finish_entry hu hv (m := 14*e) (by omega),tilt_entry _ hx.bound,
    show 14*e+e = 15*e by omega,rev,hf.reindex_entry (i := 0) (by omega)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ t.tn) (pow_ne_zero _ (neg_ne_zero.mpr t.an))) ht

structure Slab (r e : ℕ) (P : Plane K) : Prop where
  box : Box P e (5*e)
  side : Bound (dir (-(r:ℤ)) 1) P (↑((5-r)*e:ℕ))
  low : entry P 0 ((5-r)*e) ≠ 0
  high : entry P e (5*e) ≠ 0

theorem Sector.slab (h : Sector r e F) (hf : Bound (dir 1 1) F d) (hd : d = 20*e)
    (ht : entry F 0 (15*e) ≠ 0) (hp : Bound (mixed 4 1) P d) (he : F = t.pulled d P) :
    Slab r e (trans t e d F) := by
  obtain ⟨hb,hn⟩ := h.box hf hd ht hp he
  obtain ⟨hs,hl⟩ := h.finish_side hf hd t
  exact ⟨hb,hs,hl,hn⟩

structure Rows (r : ℕ) (P Q : Plane K) (J u L a c : K) : Prop where
  allowed : Allowed r
  small : Slab r 2 P
  big : Slab r 3 Q
  a₀ : (border P).coeff 0 = 0
  b₀ : (border Q).coeff 0 = 0
  c₀ : (coeffX P 1).coeff 0 = u*(border P).coeff 1
  jn : J ≠ 0
  an : a ≠ 0
  source : localJac 2 3 P Q = target u L a c J

theorem rows [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 80 2 3 60 20 4 1 20 3 15) :
    ∃ (r : ℕ) (U V : Plane K) (J u L a c : K), Rows r U V J u L a c := by
  obtain ⟨s,F,G,J,r,hJ,ht,hu,hF,hG,hf,hg,ha,hb,hj⟩ := input h
  exact ⟨r,_,_,_,_,_,_,_,hF.allowed,hF.slab hf rfl ha h.leading_left.bound ht,
    hG.slab hg rfl hb h.leading_right.bound hu,
    s.constant _ (by decide),s.constant _ (by decide),s.linear _,
    mul_ne_zero (neg_ne_zero.mpr hJ) s.tn,s.an,
    s.finish_jac (hF.tilt hf rfl s) (hG.tilt hg rfl s) (s.tilt_jac hj)⟩

end J2.TwoForty.Fifteen
