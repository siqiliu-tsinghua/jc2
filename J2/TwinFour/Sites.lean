module

public import J2.TwinFour.Input
public import J2.Parabolic.Input
public import J2.Poles.Leading
public import J2.Poles.Factors

/-! # A single linear translation and a conjugate pair of quadruple sites at each position -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

def frame (z l : K) (P : Plane K) := subst (x K) (shiftY 1 l) (center z P)

theorem frame_border (P : Plane K) (z l : K) :
    border (frame z l P) = (border P).comp (X+C z) := by
  rw [frame,border_shear _ (by decide),border_center]

theorem parity (hp : Bound (inward 3 2) P (-((3:ℤ)*m))) :
    Congruent (focus 3 2 m P) 2 m := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have hi := hp u hu
  rw [wt_inward] at hi
  norm_num [wt_inward,Nat.ModEq]
  omega

def parent (a : K) := X*(X^2-C (a^2))^4

structure Site (P Q : Plane K) (a t : K) : Prop where
  an : a ≠ 0
  tie : Tie P Q 2 3 9 3 2
  hp : Parabolic.Close (focus 3 2 18 P) 2 a t
  hq : Parabolic.Close (focus 3 2 27 Q) 3 a t
  first : border (focus 3 2 18 P) = C ((border P).coeff 18)*parent a^2
  second : border (focus 3 2 27 Q) = C ((border Q).coeff 27)*parent a^3

theorem parent_degree (a : K) : (parent a).Monic ∧ (parent a).natDegree = 9 := by
  have ht := monic_X_pow_sub_C (a^2) (by decide : (2:ℕ) ≠ 0)
  refine ⟨monic_X.mul (ht.pow 4),?_⟩
  rw [parent,natDegree_mul X_ne_zero (ht.pow 4).ne_zero,natDegree_X,natDegree_pow,
    natDegree_X_pow_sub_C]

theorem lead {n m : ℕ} (hm : m = n*9) (hp : Bound (inward 3 2) P (-((3:ℤ)*m)))
    (hv : ∃ u, u ≠ (0:K) ∧ border (focus 3 2 m P) = C u*parent a^n) :
    border (focus 3 2 m P) = C ((border P).coeff m)*parent a^n := by
  obtain ⟨u,_,hu⟩ := hv
  have hd : (parent a^n).natDegree = m := by rw [natDegree_pow,(parent_degree a).2,hm]
  have hh := hp.initial_top (by decide)
  change (border (focus 3 2 m P)).coeff m = _ at hh
  rw [hu,coeff_C_mul,← hd,coeff_natDegree,((parent_degree a).1.pow n).leadingCoeff,mul_one] at hh
  rw [hu,hh,hd]

theorem linear_path (path : Shifts 2 3 5 9 P Q U V) (t : Tie U V 2 3 9 m n)
    (hs : 2*m ≤ 3*n) :
    ∃ l, U = subst (x K) (shiftY 1 l) P ∧ V = subst (x K) (shiftY 1 l) Q := by
  induction path generalizing m n with
  | refl => exact ⟨0,by simp [shiftY],by simp [shiftY]⟩
  | @push U V H i z _ g _ h hz ih =>
    have he := h.after g hz t
    have hi : i = 1 := by
      have hp := g.ap
      by_contra hn
      have : 2*n ≤ n*i := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    subst i
    obtain ⟨l,rfl,rfl⟩ := ih g (by decide)
    refine ⟨z+l,?_,?_⟩ <;> simp [shiftY,subst_subst,add_mul,add_assoc]

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem recover (h : Orbits f g 2 1) (hm : f.Monic) (hd : f.natDegree = 9)
    (ha : a ≠ 0) (ht : f.rootMultiplicity a = 4) : f = parent a := by
  have hg : g.natDegree = 4 := by have := h.total; omega
  obtain ⟨c,hc,he⟩ := full_multiplicity h.ne hg ((h.order ha).symm.trans ht)
  have h₁ : f = C c*parent a := by
    rw [h.split,he,map_mul,map_pow,map_sub,expand_X,expand_C,expand_C,parent,pow_one]
    ring
  have hu : c = 1 := by
    have h₂ := hm.leadingCoeff
    rw [h₁,leadingCoeff_mul,leadingCoeff_C,(parent_degree a).1.leadingCoeff,mul_one] at h₂
    exact h₂
  rwa [hu,map_one,one_mul] at h₁

theorem choices :
    (live 2 3 18 5 18 0 1 9).filter (compatible 2 3 18 76) = [⟨3,2,9,7,1,[4]⟩] := by
  decide +kernel

theorem Mothers.site (h : Mothers P Q f J w) (hz : f.rootMultiplicity z = 9) :
    ∃ l a t, Site (frame z l P) (frame z l Q) a t := by
  have hi : Index 2 3 18 ((2+3)*18-5) P Q f 76 := h.idx
  have hg := h.toFace.chart hz (by decide)
  have hp : Parent (center z P) 2 18 18 := fun _ _ h _ => h
  obtain ⟨U,V,H,i,j,m,n,g,path,u,t,c,r,ho,hl⟩ := hi.choices hz hg hp (by decide +kernel)
  rw [choices,List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  obtain ⟨l,rfl,rfl⟩ := linear_path path t (by decide)
  have hn := r.col_ne t.bp
  obtain ⟨a,ha,hm⟩ := Cluster.realize hn ho (show 4 ∈ Opposite.masses g by simp [h₁])
  obtain ⟨s,hu,hv⟩ := Parabolic.close (parity (m := 18) t.first)
    (parity (m := 27) t.second) (u.child t c r a hm (by decide))
  obtain ⟨hmon,hd,hp',hq'⟩ := r.normalized t
  rw [h₀] at ho
  have he := recover ho hmon hd ha ((GD.unit_order hn a).trans hm)
  rw [he] at hp' hq'
  exact ⟨l,a,s,ha,t,hu,hv,lead rfl t.first hp',lead rfl t.second hq'⟩

end J2.TwinFour
