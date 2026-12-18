module

public import J2.Orbit360.Delay

/-! # Linear interpolation between the two cubic clusters -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

def Interpolate (P Q : Plane K) (i : ℕ) : Prop :=
  ∀ t : K, ∃ W : Plane K, AtIndex (P^2) (W*Q^2) 36 512 i 0 ∧
    ∀ u : K, (border W).eval u = 0 ↔ u = t

omit [CharZero K] [IsAlgClosed K] in
theorem pairs (h : Interpolate P Q i) (hi : i < 512)
    (hn : a ≠ 0) (hp : border P = C a*f^3) (hm : f.Monic) (hd : f.natDegree = 6)
    (hz : z ≠ t) (h₁ : f.rootMultiplicity z = 3) (h₂ : f.rootMultiplicity t = 3)
    (x : K) :
    ∃ W v w, Value ((center z P)^2) (center z W*(center z Q)^2) 18 512 i v ∧
      Value ((center t P)^2) (center t W*(center t Q)^2) 18 512 i w ∧ v+w = 0 ∧
      ∀ u, (border W).eval u = 0 ↔ u = x := by
  obtain ⟨W,hw,hW⟩ := h x
  have hp' : border (P^2) = C (a^2)*f^6 := by rw [map_pow,hp,mul_pow,← map_pow,← pow_mul]
  obtain ⟨w,he,hh⟩ := hw.all_roots hp' (pow_ne_zero _ hn) hm hd (by decide) (by decide)
    hi (xs := [z,t]) (by simp [hz]) (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> omega) (by simp [h₁,h₂])
  exact ⟨W,w z,w t,by simpa only [map_mul,map_pow,h₁] using hh z (by simp),
    by simpa only [map_mul,map_pow,h₂] using hh t (by simp),by simpa using he,hW⟩

omit [CharZero K] [IsAlgClosed K] in
theorem observe (h : Sees (center z P) (center z Q) i)
    (hw : ∀ u, (border G).eval u = 0 ↔ u = t)
    (hv : Value ((center z P)^2) (center z G*(center z Q)^2) 18 512 i v) :
    v = 0 ↔ z = t := by
  rw [h hv,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add,hw]

theorem distinguish (h₁ : Chart (center z P) (center z Q) 3 4 12 6 3)
    (h₂ : Chart (center t P) (center t Q) 3 4 12 6 3)
    (hz : z ≠ t) (hn : a ≠ 0) (hp : border P = C a*f^3)
    (hm : f.Monic) (hd : f.natDegree = 6) (hu : f.rootMultiplicity z = 3)
    (hw : f.rootMultiplicity t = 3) (h₃ : Interpolate P Q 28)
    (h₄ : Interpolate P Q 29) : False := by
  have hl := alternatives h₁
  have hr := alternatives h₂
  have he : Late (center z P) (center z Q) := by
    rcases hl with h|h
    · obtain ⟨_,x,y,hx,hy,hs,hW⟩ := pairs h₃ (by decide) hn hp hm hd hz hu hw t
      have h₀ : y = 0 := hr.elim (fun r => (observe r hW hy).mpr rfl) (fun r => r.1 hy)
      rw [h₀,add_zero] at hs
      exact (hz ((observe h hW hx).mp hs)).elim
    exact h
  rcases hr with h|h
  · obtain ⟨_,x,y,hx,hy,hs,hW⟩ := pairs h₃ (by decide) hn hp hm hd hz hu hw z
    rw [he.1 hx,zero_add] at hs
    exact hz ((observe h hW hy).mp hs).symm
  obtain ⟨_,x,y,hx,hy,hs,hW⟩ := pairs h₄ (by decide) hn hp hm hd hz hu hw t
  rw [(observe h.2 hW hy).mpr rfl,add_zero] at hs
  exact hz ((observe he.2 hW hx).mp hs)

end J2.Orbit360
