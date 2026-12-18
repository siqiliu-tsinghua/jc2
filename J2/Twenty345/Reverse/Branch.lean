module

public import J2.Twenty345.Reverse.Follow

/-! # A regular branch of depth five on the last exterior face -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}

private theorem divide_six {p q a b : ℕ} (hp : p+q = 6) (hj : a+b = 3630)
    (h₁ : Order 20 100 690 p a) (h₂ : Order 20 100 690 q b) :
    p = 3 ∧ a = 1815 := by
  unfold Order at h₁ h₂
  have hsq := sq_nonneg ((p:ℤ)-3)
  have hq : (q:ℤ) = 6-p := by omega
  rw [hq] at h₂
  norm_num at h₁ h₂
  have hsum : (a:ℤ)+b = 3630 := by omega
  have he : ((p:ℤ)-3)^2 = 0 := by nlinarith only [h₁,h₂,hsq,hsum]
  have := sq_eq_zero_iff.mp he
  have he' : p = 3 := by omega
  subst p
  obtain rfl : q = 3 := by omega
  norm_num at h₁ h₂ ⊢
  omega

def exterior (P : Plane K) := reindex (dir 2 3) (40*(3:ℤ)) 1 P
def outsideQ (Q : Plane K) := zoom 9 2 (invert 6 60 Q)

namespace Window
variable (g : Window P Q R f J 3)
include g

theorem branch (hz : (border (exterior P)).rootMultiplicity z = 20) :
    ∃ B, Tight (exterior P) (outsideQ Q) B 5 ∧ border B = (X-C z)^20 := by
  obtain ⟨hs,i,M,t,hi,hn⟩ := observe g.toInput g.level (r := 2) (l := 3) (a := 9) (by decide)
    (by decide) (by decide) (size 5)
  have hw (j : Fin 6) : j.val ≤ 5 := by omega
  obtain ⟨p,q,b,c,y,w,v,r,H,S,A,B,hp,hh,t₁,t₂,hz',_,h₁,h₂⟩ :=
    t.select (k := 20) (l := 20) (by decide) (by decide) hz
      (by norm_num [size] at hi ⊢;omega) hw hw hn
  have hr := MomentOrder.ratio_of_source hs
  have hp' := t₁.order (by decide) hr (by decide) (by norm_num [size] at hi ⊢;omega)
    (fun i => hw (y i)) (fun i => hw (w i)) h₁
  have hq' := t₂.order (by decide) hr (by decide) (by norm_num [size] at hi ⊢;omega)
    (fun i => hw (v i)) (fun i => hw (r i)) h₂
  obtain ⟨rfl,rfl⟩ := divide_six hp (by omega) hp' hq'
  exact ⟨H,⟨by decide,_,A,1815,_,_,by decide,hs,t₁,
    fun i => hw (y i),fun i => hw (w i),by decide,h₁⟩,hz'⟩

theorem path : ∃ z : K, z ≠ 0 ∧ Tight.follows (exterior P) 5 z := by
  obtain ⟨z,hn,hz⟩ := g.root
  have hp : Bound (dir 2 3) P (40*(3:ℤ)) := g.level
  obtain ⟨B,h,he⟩ := g.branch (z := z) (by rw [exterior,hp.border_reindex];exact hz)
  exact ⟨z,hn,h.follow he⟩

end Window

end J2.Twenty345.Reverse
