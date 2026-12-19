module

public import J2.ThreeEightyFour.HalfChart0
public import J2.ThreeEightyFour.HalfChart1
public import J2.ThreeEightyFour.HalfChart2
public import J2.ThreeEightyFour.HalfChart3
public import J2.ThreeEightyFour.HalfChart4
public import J2.ThreeEightyFour.HalfChart5
public import J2.ThreeEightyFour.HalfChart6

/-! # The seven parameter charts for the two types of cubics -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good Check.Box

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

def quad (a b : K) := linear a+C b*X^2

def top (a b d : K) := quad a b+C d*X^3

omit [CharP K 19] in
theorem coeffs (a b d : K) : (top a b d).coeff 0 = 1 ∧ (top a b d).coeff 1 = a ∧
    (top a b d).coeff 2 = b ∧ (top a b d).coeff 3 = d := by
  simp [top,quad,linear,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]

theorem read (h : contract 19 f = twist (quad a b)) :
    f.coeff 19 = a^19 ∧ f.coeff 38 = b^19 := by
  have hi (i : ℕ) := congrArg (fun u : K[X] => u.coeff i) h
  have hu := hi 1
  have hv := hi 2
  simp only [coeff_contract (by decide : 19 ≠ 0),twist,coeff_map,frobenius_def] at hu hv
  simpa [quad,linear,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X] using And.intro hu hv

variable [Infinite K]

local macro "chart_eval " h:term " with " c:ident : tactic =>
  `(tactic| (
    intro t
    unfold $c
    simp only [($h),Code.scale,Form.eval_add,Form.eval_mul,Form.eval_power,
      Form.eval_fst,Form.eval_snd,Form.eval_third]
    repeat rw [Form.eval_ofNat]
    norm_num [top,quad,linear] <;> ring <;> simp))

local macro "chart_coeff " h:term " with " c:ident : tactic =>
  `(tactic| (
    rw [($h),← frobenius_def]
    unfold $c
    simp only [Form.eval_power,Form.eval_mul,Form.eval_add,Form.eval_fst,
      Form.eval_snd,map_mul,map_add,map_ofNat,_root_.map_zero,frobenius_def]
    repeat rw [Form.eval_ofNat]
    all_goals norm_num))

theorem test0 (ha : A = top a b d) (ht : T = quad a b)
    (h : contract 19 (A^11*T^7) = twist (quad (7*a) (13*b)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (b : K) = 0 ∧ (d : K) = 0 by simpa using this
  refine Chart.force Chart0.valid ⟨a,b,d,0⟩ ?_ ?_ (by intro h; contradiction)
    (by intro h; contradiction) ?_ ?_ bad
  · chart_eval ha with Chart0.data
  · chart_eval ht with Chart0.data
  · chart_coeff h1 with Chart0.data
  · chart_coeff h2 with Chart0.data

theorem test1 (ha : A = linear a^2*linear b+C d*X^3) (ht : T = linear b)
    (h : contract 19 (A^11*T^7) = twist (quad (13*a+7*b) (0)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (b : K) = 0 ∧ (d : K) = 0 by simpa using this
  refine Chart.force Chart1.valid ⟨a,b,d,0⟩ ?_ ?_ (by intro h; contradiction)
    (by intro h; contradiction) ?_ ?_ bad
  · chart_eval ha with Chart1.data
  · chart_eval ht with Chart1.data
  · chart_coeff h1 with Chart1.data
  · chart_coeff h2 with Chart1.data

theorem test2 (ha : A = linear a^2+C d*X^3) (ht : T = linear b^2)
    (h : contract 19 (A^11*T^7) = twist (quad (b+13*a) (13*(a*b))))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (b : K) = 0 ∧ (d : K) = 0 by simpa using this
  refine Chart.force Chart2.valid ⟨a,b,d,0⟩ ?_ ?_ (by intro h; contradiction)
    (by intro h; contradiction) ?_ ?_ bad
  · chart_eval ha with Chart2.data
  · chart_eval ht with Chart2.data
  · chart_coeff h1 with Chart2.data
  · chart_coeff h2 with Chart2.data

theorem test3 (ha : A = linear a) (ht : T = linear a+C d*X^3)
    (h : contract 19 (A^11*T^7) = twist (quad (7*a) (0)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ d = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (0 : K) = 0 ∧ (d : K) = 0 by simpa using this
  refine Chart.force Chart3.valid ⟨a,0,d,0⟩ ?_ ?_ (fun _ => rfl)
    (by intro h; contradiction) ?_ ?_ bad
  · chart_eval ha with Chart3.data
  · chart_eval ht with Chart3.data
  · chart_coeff h1 with Chart3.data
  · chart_coeff h2 with Chart3.data

theorem test4 (ha : A = linear a) (ht : T = linear (6*a)*linear b^2)
    (h : contract 19 (A^11*T^7) = twist (quad (b) (0)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ b = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (b : K) = 0 ∧ (0 : K) = 0 by simpa using this
  refine Chart.force Chart4.valid ⟨a,b,0,0⟩ ?_ ?_ (by intro h; contradiction)
    (fun _ => rfl) ?_ ?_ bad
  · chart_eval ha with Chart4.data
  · chart_eval ht with Chart4.data
  · chart_coeff h1 with Chart4.data
  · chart_coeff h2 with Chart4.data

theorem test5 (ha : A = (1 : K[X])) (ht : T = top (3*a) (3*a^2) d)
    (h : contract 19 (A^11*T^7) = twist (quad (0) (0)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ d = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (0 : K) = 0 ∧ (d : K) = 0 by simpa using this
  refine Chart.force Chart5.valid ⟨a,0,d,0⟩ ?_ ?_ (fun _ => rfl)
    (by intro h; contradiction) ?_ ?_ bad
  · chart_eval ha with Chart5.data
  · chart_eval ht with Chart5.data
  · chart_coeff h1 with Chart5.data
  · chart_coeff h2 with Chart5.data

theorem test6 (ha : A = (1 : K[X])) (ht : T = quad (3*a) (3*a^2)*linear b^2)
    (h : contract 19 (A^11*T^7) = twist (quad (b) (0)))
    (bad : Bad (A^13*T^10)) : a = 0 ∧ b = 0 := by
  obtain ⟨h1,h2⟩ := read h
  suffices a = 0 ∧ (b : K) = 0 ∧ (0 : K) = 0 by simpa using this
  refine Chart.force Chart6.valid ⟨a,b,0,0⟩ ?_ ?_ (by intro h; contradiction)
    (fun _ => rfl) ?_ ?_ bad
  · chart_eval ha with Chart6.data
  · chart_eval ht with Chart6.data
  · chart_coeff h1 with Chart6.data
  · chart_coeff h2 with Chart6.data

end J2.ThreeEightyFour.Half
