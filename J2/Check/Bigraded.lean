module

public import J2.Check.ProjectRows

/-! # Two weighted normalizations retaining a nonzero coordinate in each group -/

@[expose] public section
noncomputable section
namespace J2.Check
open IsLocalRing

def bigraded (t l : List ℕ) (w v : ℕ → ℕ) (k : ℕ) (ps : List Sum) : Bool :=
  graded (t++l) w k ps && (t.all fun i => v i == 0) &&
    (l.all fun i => 0 < v i) && ps.all (sameWeight (t++l) v k)

variable {K : Type*} [Field K] {σ : ℕ → K} {t l : List ℕ} {w v : ℕ → ℕ} {p k x : ℕ}
    {ps : List Sum}

theorem Zeroes.scale (h : Zeroes σ ps) (hg : graded l w k ps) (d : K) :
    ∃ τ : ℕ → K, Zeroes τ ps ∧ ∀ i ∈ l, value τ i = value σ i*d^w i := by
  simp only [graded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  let τ := fun i => σ i*d^w i
  have he (i : ℕ) (hi : i ∈ l) : value τ i = value σ i*d^w i := by
    rw [value_prime τ (hg.1 _ hi).1,value_prime σ (hg.1 _ hi).1]
  exact ⟨τ,fun f hf => sameWeight_eval he (hg.2 _ hf) (h _ hf),he⟩

theorem Zeroes.chart (h : Zeroes σ ps) (hg : bigraded t l w v k ps)
    (hx : x ∈ t) (hw : w x = 1) (hn : value σ x ≠ 0) (hl : ∃ i ∈ l, value σ i ≠ 0) :
    ∃ τ : ℕ → K, Zeroes τ ps ∧ value τ x = 1 ∧ ∃ i ∈ l, value τ i ≠ 0 := by
  simp only [bigraded,Bool.and_eq_true] at hg
  obtain ⟨τ,hs,he⟩ := h.scale hg.1.1.1 (value σ x)⁻¹
  obtain ⟨i,hi,hv⟩ := hl
  refine ⟨τ,hs,?_,i,hi,?_⟩
  · rw [he _ (List.mem_append_left _ hx),hw,pow_one,mul_inv_cancel₀ hn]
  rw [he _ (List.mem_append_right _ hi)]
  exact mul_ne_zero hv (pow_ne_zero _ (inv_ne_zero hn))

/-- First normalize the leading coordinates. A second dilation fixes all of
them and gives the lower coordinates a nonzero reduction as well. -/
theorem Zeroes.biproject [CharZero K] [IsAlgClosed K] (h : Zeroes σ ps) (hp : p.Prime)
    (hg : bigraded t l w v k ps) (ht : ∃ i ∈ t, value σ i ≠ 0)
    (hl : ∃ i ∈ l, value σ i ≠ 0) :
    ∃ (O : ValuationSubring K) (_ : CharP (ResidueField O) p) (ρ : ℕ → ResidueField O),
      Zeroes ρ ps ∧ (∃ i ∈ t, value ρ i ≠ 0) ∧ ∃ i ∈ l, value ρ i ≠ 0 := by
  classical
  obtain ⟨O,hO⟩ := Good.over_prime K hp
  simp only [bigraded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hg
  obtain ⟨⟨⟨hw,hv⟩,hpos⟩,hf⟩ := hg
  have hpr : ∀ i ∈ t ++ l, Nat.Prime i ∧ 0 < w i := by
    simp only [graded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
    exact hw.1
  let I := {i // i ∈ t}
  let L := {i // i ∈ l}
  let _ : Fintype I := Fintype.ofFinset t.toFinset (fun _ => List.mem_toFinset)
  let _ : Fintype L := Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)
  obtain ⟨d,hd,hint,i,hi⟩ := Good.weighted O (fun i : I => value σ i.val)
    (fun i => w i.val) (fun i => (hpr _ (List.mem_append_left _ i.property)).2)
    (by obtain ⟨a,ha,hn⟩ := ht; exact ⟨⟨a,ha⟩,hn⟩)
  obtain ⟨τ,hs,he⟩ := h.scale hw d
  obtain ⟨e,_,hint',j,hj⟩ := Good.weighted O (fun j : L => value τ j.val)
    (fun j => v j.val) (fun j => hpos _ j.property) (by
      obtain ⟨b,hb,hn⟩ := hl
      refine ⟨⟨b,hb⟩,?_⟩
      change value τ b ≠ 0
      rw [he _ (List.mem_append_right _ hb)]
      exact mul_ne_zero hn (pow_ne_zero _ hd))
  have hmem (x : ℕ) (hx : x ∈ t ++ l) : value τ x*e^v x ∈ O := by
    rcases List.mem_append.mp hx with h₁|h₂
    · rw [hv _ h₁,pow_zero,mul_one,he x hx]
      exact hint ⟨x,h₁⟩
    exact hint' ⟨x,h₂⟩
  let f : ℕ → O := fun x => if hx : x ∈ t ++ l then ⟨_,hmem x hx⟩ else 0
  have hr (x : ℕ) (hx : x ∈ t ++ l) : value (O.subtype ∘ f) x = value τ x*e^v x := by
    rw [value_prime _ (hpr x hx).1,Function.comp_apply,show f x = _ from dite_eq_left hx]
    rfl
  have unit (x : ℕ) (hx : x ∈ t ++ l) (hu : value τ x*e^v x = 1) :
      value (residue O ∘ f) x ≠ 0 := by
    have ha := hr x hx
    rw [← map_value,hu] at ha
    have hu' : value f x = 1 := O.subtype_injective (by rw [ha,map_one])
    rw [← map_value,hu',map_one]
    exact one_ne_zero
  refine ⟨O,hO,residue O ∘ f,?_,⟨i.val,i.property,unit i.val (List.mem_append_left _ i.property) ?_⟩,
    j.val,j.property,unit j.val (List.mem_append_right _ j.property) hj⟩
  · intro s hq
    have ha := sameWeight_eval hr (hf _ hq) (hs _ hq)
    have hz : eval f s = 0 := O.subtype_injective (by rw [map_eval,map_zero,ha])
    rw [← map_eval,hz,map_zero]
  rw [hv _ i.property,pow_zero,mul_one,he _ (List.mem_append_left _ i.property)]
  exact hi

end J2.Check
