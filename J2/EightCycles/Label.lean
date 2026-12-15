module

public import J2.EightCycles.Eliminate

/-! # Two conjugate degree-eight polynomials up to a common scale -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g l : Polynomial K} {x y z u : K}

def line : ℕ → ℕ × ℤ × ℕ
  | 0 => ⟨0,1,1⟩
  | 1 => ⟨0,42,19⟩
  | 2 => ⟨1458,36453,17689⟩
  | 3 => ⟨344088,2485160,2352637⟩
  | 4 => ⟨31514670,99684945,312900721⟩
  | 5 => ⟨1414407258,2203368156,41615795893⟩
  | 6 => ⟨4549607352,2625241023,790700121967⟩
  | 7 => ⟨43703936370,-12236601798,105163116221611⟩
  | 8 => ⟨495045794556,-674553284892,97906861202319841⟩
  | _ => ⟨0,0,1⟩

def value (u : K) (i : ℕ) : K :=
  ((line i).1*u+(line i).2.1)/(line i).2.2

theorem Rows.label (h : Rows x y z) (hx : x ≠ 0) :
    ∃ u : K, u^2+3 = 0 ∧ y = x^2*((810*u+5617)/17689) ∧
      z = x^3*((124659*u+167103)/4705274) := by
  let u := (17689*y-5617*x^2)/(810*x^2)
  have hy : y = x^2*((810*u+5617)/17689) := by
    dsimp [u]
    field_simp
    ring
  have hv := h.linear hx
  have ht := h.quadratic hx
  rw [hy] at hv ht
  refine ⟨u,?_,hy,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    linear_combination 49*ht/656100
  · linear_combination hv/960260

set_option maxHeartbeats 1000000 in
theorem Solved.coefficients (h : Solved f g x y z) (hf : f.coeff 0 = 1)
    (hu : u^2+3 = 0) (hy : y = x^2*((810*u+5617)/17689))
    (hz : z = x^3*((124659*u+167103)/4705274)) :
    ∀ i ≤ 8, f.coeff i = x^i*value u i := by
  intro i hi
  interval_cases i
  · norm_num [hf,value,line]
  · rw [h.f1]
    norm_num [value,line]
    ring
  · rw [h.f2,hy]
    norm_num [value,line]
    ring
  · rw [h.f3,hy,hz]
    norm_num [value,line]
    ring
  · rw [h.f4,hy,hz]
    norm_num [value,line]
    linear_combination x^4*(20549052/11577326677)*hu
  · rw [h.f5,hy,hz]
    norm_num [value,line]
    linear_combination x^5*(155817792612/66210731265763)*hu
  · rw [h.f6,hy,hz]
    norm_num [value,line]
    linear_combination x^6*(1417176*(52245*u+11632852)/16354050622643461)*hu
  · rw [h.f7,hy,hz]
    norm_num [value,line]
    linear_combination x^7*(1033121304*(171*u+7103)/50583458902594891)*hu
  · rw [h.f8,hy,hz]
    norm_num [value,line]
    linear_combination x^8*(28697814*(34938378*u+247887305)/2025007610247581271403)*hu

theorem parameters (h : Jet 2 3 13 f g) (hf : f.natDegree = 8) (hg : g.natDegree ≤ 5) :
    ∃ x u : K, x ≠ 0 ∧ u^2+3 = 0 ∧ ∀ i ≤ 8, f.coeff i = x^i*value u i := by
  obtain ⟨l,s⟩ := system h hf hg
  have r := s.solve.rows h hf s.dg
  have hx := r.nonzero s.top
  obtain ⟨u,hu,hy,hz⟩ := r.label hx
  exact ⟨_,u,hx,hu,s.solve.coefficients s.data.f0 hu hy hz⟩

end J2.EightCycles
