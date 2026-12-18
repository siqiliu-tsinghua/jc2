module

public import J2.Twenty345.Reverse.Quarter

/-! # Only one half or three halves can be the first nontrivial slope -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}
variable {v : Weight}

theorem drop (h : Input P Q R f J) (hp : Level w P 40) (hm : MonoRow w P 40)
    (hh : ∀ u t : ℤ, 0 < u → 0 < t →
      let g := blend w v u t
      0 < g 0 ∧ g 0 < 4*g 1 ∧ g 1 ≤ 6*g 0 ∧ ¬ g 0 ∣ 2*g 1) : Level v P 40 := by
  have hx := (hm.top v).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hx
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hx hn
  have he : u*(↑(40:ℕ)*w 1)+t*(↑(40:ℕ)*v 1) = ↑(40:ℕ)*blend w v u t 1 := by
    simp only [blend];ring
  rw [he] at hb hd
  obtain ⟨hx',hy,hg,hv⟩ := hh u t hu ht
  have hm' := between h hx' hy hg hb hv
  rw [hm'.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

private theorem no_int {u t n : ℤ} (hu : 0 < u) (hl : u*n < 2*t) (hr : 2*t < u*(n+1)) :
    ¬ u ∣ 2*t := by
  rintro ⟨k,hk⟩
  have h₁ : n < k := lt_of_mul_lt_mul_left (by omega) hu.le
  have h₂ : k < n+1 := lt_of_mul_lt_mul_left (by omega) hu.le
  omega

structure Window (P Q R : Plane K) (f : K[X]) (J : K) (l : ℕ) : Prop
    extends Input P Q R f J where
  width : l = 1 ∨ l = 3
  level : Level (dir 2 l) P 40
  split : ¬ MonoRow (dir 2 l) P 40

theorem windows (h : Input P Q R f J) :
    ∃ U V W l, Window U V W f J l := by
  obtain ⟨U,V,W,g,hp⟩ := cap h
  by_cases hm : MonoRow (dir 2 3) U 40
  · have hd : Level (dir 1 1) U 40 := by
      apply drop g hp hm
      intro u t hu ht
      simp only [blend,dir_zero,dir_one]
      exact ⟨by omega,by omega,by omega,no_int (n := 2) (by omega) (by omega) (by omega)⟩
    obtain ⟨z,hz⟩ := diagonal g hd
    obtain ⟨hb,hf⟩ := hz.translate hd (by decide) (n := 1) rfl
    have hs := shift g (by decide : 0 < 1) (by decide) z
    have hl := drop (v := dir 2 1) hs hb hf (by
      intro u t hu ht
      simp only [blend,dir_zero,dir_one]
      exact ⟨by omega,by omega,by omega,no_int (n := 1) (by omega) (by omega) (by omega)⟩)
    refine ⟨_,_,_,1,hs,.inl rfl,hl,fun hm => quarter hs (drop hs hl hm ?_)⟩
    intro u t hu ht
    simp only [blend,dir_zero,dir_one]
    exact ⟨by omega,by omega,by omega,no_int (n := 0) (by omega) (by omega) (by omega)⟩
  exact ⟨U,V,W,3,g,.inr rfl,hp,hm⟩

end J2.Twenty345.Reverse
