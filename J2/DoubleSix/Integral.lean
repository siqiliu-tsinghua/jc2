module

public import J2.DoubleSix.Type
public import J2.DoubleSix.Probe

/-! # Separating the two integral children without higher trace powers -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}
variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem observe (h : Sees (center z P) (center z Q) p i)
    (ha : a ≠ 0) (hv : Value (center z P) (center z (testAt a t*Q^p)) 6 256 i v) :
    v = 0 ↔ z = t := by
  rw [map_mul,map_pow] at hv
  rw [h hv,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add,probe_root ha]

omit [CharZero K] [IsAlgClosed K] in
theorem silence (h : Late (center z P) (center z Q))
    (hv : Value (center z P) (center z (testAt a t*Q^1)) 6 256 16 v) : v = 0 := by
  rw [map_mul,map_pow] at hv
  exact h.1 hv

theorem distinguish (h₁ : Chart (center z P) (center z Q) 2 3 12 6 3)
    (h₂ : Chart (center t P) (center t Q) 2 3 12 6 3)
    (hz : z ≠ t) (ha : a ≠ 0) (hn : b ≠ 0) (hp : border P = C b*f^2)
    (hm : f.Monic) (hd : f.natDegree = 6) (hu : f.rootMultiplicity z = 3)
    (hw : f.rootMultiplicity t = 3)
    (h₃ : ∀ u, AtIndex P (testAt a u*Q^1) 12 256 16 0)
    (h₄ : ∀ u, AtIndex P (testAt a u*Q^3) 12 256 88 0) : False := by
  have hl := alternatives h₁
  have hr := alternatives h₂
  have he : Late (center z P) (center z Q) := by
    rcases hl with h|h
    · obtain ⟨x,y,hx,hy,hs⟩ := pair (h₃ t) (by decide) hn hp hm hd hz hu hw
      have h₀ : y = 0 := hr.elim (fun r => (observe r ha hy).mpr rfl) (fun r => silence r hy)
      rw [h₀,add_zero] at hs
      exact (hz ((observe h ha hx).mp hs)).elim
    exact h
  rcases hr with h|h
  · obtain ⟨x,y,hx,hy,hs⟩ := pair (h₃ z) (by decide) hn hp hm hd hz hu hw
    rw [silence he hx,zero_add] at hs
    exact hz ((observe h ha hy).mp hs).symm
  obtain ⟨x,y,hx,hy,hs⟩ := pair (h₄ t) (by decide) hn hp hm hd hz hu hw
  rw [(observe h.2 ha hy).mpr rfl,add_zero] at hs
  exact hz ((observe he.2 ha hx).mp hs)

theorem Integral.impossible (h : Integral (center a P) (center a Q) H z t)
    (g : Mother P Q f J a) (hp : Level (dir 1 1) P 36)
    (hq : Level (dir 1 1) Q 54) : False := by
  have ht := h.tie
  obtain ⟨hm,hd,⟨α,hα,hA⟩,_⟩ := h.split.normalized ht
  have h₁ := h.chart.child ht h.cut h.split z h.one (by decide)
  have h₂ := h.chart.child ht h.cut h.split t h.two (by decide)
  refine distinguish (P := focus 1 1 (2*6) (center a P)) (Q := focus 1 1 (3*6) (center a Q))
    h₁ h₂ h.ne g.nz hα hA hm hd ((GD.unit_order (h.split.col_ne ht.bp) z).trans h.one)
    ((GD.unit_order (h.split.col_ne ht.bp) t).trans h.two) ?_ ?_
  · exact fun u => h.probe (i := 24) g hp hq u (by decide) (by decide) (by decide)
      (by decide) rfl (by decide)
  exact fun u => h.probe (i := 132) g hp hq u (by decide) (by decide) (by decide)
    (by decide) rfl (by decide)

end J2.DoubleSix
