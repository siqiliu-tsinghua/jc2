module

public import J2.NineTwelve.Nine
public import J2.NineTwelve.Twelve
public import J2.NineTwelve.Rims
public import J2.Poles.Opposed

/-! # Exclusion of the mixed column of orders 12, 9 and 3 -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

open DoubleRim

/-- The unweighted residue makes the two contributions opposite. The
quadratic numerator recovers the sum of the two tangent coefficients. -/
theorem contradiction (g : Data 2 3 12 3 24 1 P Q R f J)
    (h₉ : f.rootMultiplicity 0 = 9) (h₁₂ : f.rootMultiplicity b = 12)
    (h₃ : f.rootMultiplicity t = 3) (hp : Rim 24 P d) (hq : Rim 36 Q d) : False := by
  have h := g.toFace
  have hb : b ≠ 0 := by rintro rfl; omega
  have hl (z : K) (hz : z ≠ 0) (hz' : z ≠ b) : f.rootMultiplicity z ≤ 3 := by
    have hh := three_orders h.monic.ne_zero hz hz' hb.symm
    rw [h₉,h₁₂,h.degree] at hh
    omega
  obtain ⟨i,hi⟩ := CommonRow.index h (z := b) (by omega) (by omega)
  obtain ⟨rfl,_⟩ := force h h₁₂ h₃ hi
  have h₀ := Rim.vanish (i := 13) g.table.monic hp hq (by decide) (by decide) (by decide) 180
  obtain ⟨w,hw,hw'⟩ := h.opposed h₀ h₉ h₁₂ (by decide) (by decide) hb.symm hl
    (by decide) (by decide) (by decide)
  obtain ⟨u,p,hp',hn,he,hs⟩ := nine h h₉ hi hw
  obtain ⟨v,q,hq',hm,hf,ht⟩ := twelve h h₁₂ hb h₃ hi hw'
  have hc : Rim 1 (curve b u (d-u)) d := by
    simpa only [add_sub_cancel] using (curve_shape b u (d-u)).2
  have h₁ := Rim.vanish (i := 14) g.table.monic hp (hc.mul hq)
    (by decide) (by decide) (by decide) 180
  obtain ⟨l,hL,hL'⟩ := h.opposed_multiple h₁ h₉ h₁₂ (by decide) (by decide) hb.symm hl
    (by decide) (by decide) (by decide)
  rw [hs _ _ _ hL,neg_zero] at hL'
  have hd : d = u+v := by linear_combination -(ht _ _ hL')
  subst d
  have hh := DoubleRim.compare hp hq hb hp' hq' hn hm h.jn h.equation
  rw [neg_neg] at hf
  apply he
  rw [eq_neg_of_add_eq_zero_left hh,neg_sq,hf]

theorem exclude (h : Data 2 3 12 3 24 5 P Q R f J)
    (h₉ : f.rootMultiplicity a = 9) (h₁₂ : f.rootMultiplicity b = 12)
    (h₃ : f.rootMultiplicity t = 3) : False := by
  have ht (z : K) : (f.comp (X+C a)).rootMultiplicity (z-a) = f.rootMultiplicity z := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel]
  have h₀ := (ht a).trans h₉
  rw [sub_self] at h₀
  obtain ⟨U,V,W,d,g,hp,hq⟩ := rims (h.translate a) ((ht b).trans h₁₂) ((ht t).trans h₃)
  exact contradiction g h₀ ((ht b).trans h₁₂) ((ht t).trans h₃) hp hq

end J2.NineTwelve
