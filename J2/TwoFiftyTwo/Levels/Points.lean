module

public import J2.TwoFiftyTwo.Table
public import J2.TwoFiftyTwo.Width
public import J2.Path.UniqueCenter
public import J2.Path.SingleOrbit
public import J2.Twin.Input

/-! # The two levels of mass fifteen carry the same terminal branch -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Levels
open Polynomial Poles Residue Sieve Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {z t : K} {r k j : ℕ} {A : Polynomial K}

def Unique (r k : ℕ) : Prop :=
    (remaining 252 254).filter (fun t => decide (t.candidate.g = 36 ∧
      t.candidate.shape.r = r ∧ t.candidate.shape.s = 7 ∧ t.height = 6)) =
      [track r 7 30 6 15 6 3 1 3 2 k ⟨15,3,[]⟩ [15,15]]

theorem two : Unique 2 4 := by unfold Unique; rw [to254]; decide +kernel

theorem three : Unique 3 5 := by unfold Unique; rw [to254]; decide +kernel

theorem Unique.place (a : Unique r k) (h : Horizontal P Q T r 7 30 6)
    (ht : 6 < (row T).rootMultiplicity t) :
    masses (row T) = [15,15] ∧ (row T).rootMultiplicity t = 15 ∧
    ∃ U w, Branch (translateX t P) (translateX t Q) U w 36 r 7 15 6 3 1 3 2 k := by
  obtain ⟨U,w,M,B,u,v,D,c,l,p,g,he,hm⟩ := h.routed ht (lo := 252) (hi := 254)
    (by decide) (by decide)
  have hl : track r 7 30 6 M B u v D c l p (masses (row T)) ∈
      [track r 7 30 6 15 6 3 1 3 2 k ⟨15,3,[]⟩ [15,15]] := by
    rw [← a]
    exact List.mem_filter.mpr ⟨g.remaining_mem hm,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩
  simp only [List.mem_singleton,track,Track.mk.injEq,Candidate.mk.injEq,Case.mk.injEq,
    Sieve.Edge.mk.injEq,true_and] at hl
  rcases hl with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,hL⟩
  exact ⟨hL,he.symm,_,_,g.toBranch⟩

theorem Unique.other (a : Unique r k) (h : Horizontal P Q T r 7 30 6)
    (hc : Centered P Q r 7 30 6 15) :
    ∃ (t : K) (U : Plane K) (w : K), t ≠ 0 ∧
      Branch (translateX t P) (translateX t Q) U w 36 r 7 15 6 3 1 3 2 k := by
  classical
  have ho := h.order_zero hc
  have hl := (a.place h (t := 0) (by omega)).1
  have hu (b : K) : 15 ∣ (row T).rootMultiplicity b := by
    rcases Nat.eq_zero_or_pos ((row T).rootMultiplicity b) with hz|hp
    · rw [hz]; exact dvd_zero _
    have hm := (masses_mem (row T)).mpr ⟨b,(GD.root_mem h.ne).mpr hp,rfl⟩
    simp [hl] at hm
    rw [hm]
  obtain ⟨d,t,hd,ht,he⟩ := Twin.two_equal (by decide : 0 < 15) h.ne h.degree ho hu
  have hh : (row T).rootMultiplicity t = 15 := by
    rw [he,rootMultiplicity_mul (he ▸ h.ne),rootMultiplicity_C,zero_add,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
        (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_eq_zero (by simp [IsRoot,ht]),
      zero_add,order_pow (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C,ite_eq_left rfl,Nat.mul_one]
  obtain ⟨_,_,U,w,g⟩ := a.place h (t := t) (by omega)
  exact ⟨_,_,_,ht,g⟩

structure Profile (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (r k j : ℕ) : Prop where
  shape : Unique r k
  heavy : 0 < k
  less : k < 6
  count : r*3+j = 21
  single : ((Sieve.Edge.mk 15 6 3 1 3 2 k).corners r 7).all (fun t =>
    decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ 1 ∨ i = k)) = true
  index : Initial K r k j

theorem four : Profile K 2 4 15 :=
  ⟨two,by decide,by decide,rfl,by decide +kernel,initial_four⟩

theorem five : Profile K 3 5 12 :=
  ⟨three,by decide,by decide,rfl,by decide +kernel,initial_five⟩

theorem Profile.pole (h : Profile K r k j) (g : Branch P Q H z 36 r 7 15 6 3 1 3 2 k)
    (hp : Top (axis 1) P (↑(r*6:ℕ))) (hr : Fraction P Q (r*6) A R)
    (hd : A*slice P (r*6) ≠ 0) :
    slice R (r*6-1) ≠ 0 ∧ (A*slice P (r*6)).rootMultiplicity 0 ≤
      (slice R (r*6-1)).rootMultiplicity 0+3 := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 1) (by decide) h.single
  exact Initial.direct h.index g hz h.heavy h.less hl h.count hp hr hd

end J2.TwoFiftyTwo.Levels
