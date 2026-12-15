module

public import J2.DoubleSeven.Exterior

/-! # Only the weight (3,2) can follow a pure diagonal -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

namespace Twin

theorem followed (h : Twin P Q R f J) (hp : Top (dir 1 1) P 40)
    (hm : (faceCol (dir 1 1) 40 P).rootMultiplicity 0 = 40) :
    Top (dir 3 2) P 80 ∧ (faceCol (dir 3 2) 80 P).natDegree = 40 ∧
      (faceCol (dir 3 2) 80 P).rootMultiplicity 0 < 40 := by
  obtain ⟨v,L,hy,hx,hl,ht,hd,hz⟩ := next_from_diagonal (l := 0) (m := 40) hp hm
    rfl (fun hw => h.uncapped (hw.mono (by decide)))
  obtain ⟨i,j,hi,hij,hc,_,ht',hf⟩ := primitive ht hy hx hl
  rw [hf] at hd hz
  norm_num at ht' hd hz
  have hl' : (j:ℤ)*8 < i*40 := by
    by_contra! hn
    apply h.uncapped
    intro d hmem
    have hs := ht'.bound _ hmem
    rw [wt_axis]
    rw [wt_dir] at hs
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℤ) by omega)
    have := mul_nonneg (Int.natCast_nonneg (d 1)) (Int.natCast_nonneg i)
    omega
  obtain ⟨r,hr,hu,hv,hdiv⟩ := h.obstruction hi hij hc ht' hl' hd hz
  rcases initial_cases hi hij hr hu (hv.imp_left And.left) hdiv with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ht2 : Top (dir 2 1) P 40 := ht'
    have hz2 : (faceCol (dir 2 1) 40 P).rootMultiplicity 0 = 24 :=
      (hv.resolve_right (by decide)).2
    exact absurd (h.beyond_eight (p := 2) (by decide) rfl ht2 hz2).1 (by decide)
  · have ht3 : Top (dir 3 1) P 40 := ht'
    have ha := span_dvd (by decide : 0 < 3) ht3 (E := 8)
      (fun z _ => h.guides.2.orders (by decide) (by decide) (by decide) ht3 z)
    change (faceCol (dir 3 1) 40 P).natDegree = 40 at hd
    change (faceCol (dir 3 1) 40 P).rootMultiplicity 0 < 40 at hz
    norm_num at ha
    have hz3 : (faceCol (dir 3 1) 40 P).rootMultiplicity 0 = 16 := by omega
    exact absurd (h.beyond_eight (p := 3) (by decide) rfl ht3 hz3).1 (by decide)
  · exact (h.uncapped (h.guides.2.cap (k := 4) (by decide) rfl ht'.bound)).elim
  exact ⟨ht',hd,hz⟩

end Twin

end J2.DoubleSeven
