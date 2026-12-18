module

public import J2.Seven360.Sign

/-! # The fourth moment cannot cancel at three sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Cleared Seven348.Triple
open Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {O : ValuationSubring K} {S N : Polynomial (ResidueField O)}

omit [CharZero K] [IsAlgClosed K] in
theorem not_affine (p : Projection O (base r) M S N) (ha : A.natDegree ≤ 1) (k : K)
    (h : ∀ z ∈ ({r,1,0} : Finset K), ∀ y, Red O z y → Red O (k*A.eval z) (N.eval y)) :
    False := by
  obtain ⟨w,hw⟩ := p.base
  have h₀ := h 0 (by simp) _ (Red.zero _)
  have h₁ := h 1 (by simp) _ (Red.one _)
  let F : Polynomial (ResidueField O) := C (N.eval 1-N.eval 0)*X+C (N.eval 0)
  have hf : F.natDegree ≤ 1 := by unfold F; compute_degree
  have hn : (N-S).natDegree ≤ 2 := by
    apply Nat.le_of_lt_succ
    apply GD.degree_drop _ _ (by decide : 0 < 3)
    · exact (natDegree_sub_le ..).trans (by rw [p.size,p.degree]; exact le_rfl)
    rw [coeff_sub,← p.size,coeff_natDegree,p.mother.leadingCoeff,p.size,← p.degree,
      coeff_natDegree,p.monic.leadingCoeff,sub_self]
  have he : N-S-F = 0 := by
    refine w.vanish ((natDegree_sub_le ..).trans (by omega)) ?_
    intro y hy
    obtain ⟨z,hz,hr⟩ := hw _ hy
    have hx := (h₁.sub h₀).mul hr
    have hh := (h _ hz _ hr).eq (hx.add h₀) (by
      obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one ha
      simp only [eval_add,eval_mul,eval_C,eval_X]
      ring)
    unfold F
    rw [eval_sub,eval_sub,hy,sub_zero,eval_add,eval_mul,eval_C,eval_X,eval_C,hh,sub_self]
  have hi := coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < 2)
  rw [← sub_eq_zero.mp he,coeff_sub] at hi
  exact p.distinct hi

omit [CharZero K] [IsAlgClosed K] in
theorem base_of (hr : r ≠ 0) (hr' : r ≠ 1) :
    ({r,1,0} : Finset K).card = 3 ∧ nodes {r,1,0} = base r := by
  simp [nodes,base,hr,hr']
  ring

theorem live (h : Sites 24 P Q f J {r,1,0} M) (hr : r ≠ 0) (hr' : r ≠ 1)
    (hn : 100 ≤ n) (hw : AtIndex P Q 48 n 4 0) : False := by
  let s : Finset K := {r,1,0}
  obtain ⟨hc,hs⟩ := base_of hr hr'
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨G,hG,hg⟩ := c.deficit h hc hn hw
  obtain ⟨L,hL,he⟩ := h.reduced (by omega)
  have hm : M.natDegree = 3 := by have := h.width; omega
  obtain ⟨D,k,hk,d⟩ := clock_data (nodes_monic _) h.top
    ((nodes_degree _).trans hc) hm (show L.natDegree = 12 by omega) he
  have signs (z : K) (hz : z ∈ s) := c.sign h hz (hg z hz)
  rw [hs] at d
  simp only [hs] at signs
  choose! u σ hu using signs
  let χ : K → K := fun z => Check.value (σ z) 257
  obtain ⟨A,θ,hA,hθ,hh,ht⟩ := Conjugate.place
    (show (s.image χ).card ≤ 3 from Finset.card_image_le.trans hc.le)
  obtain ⟨S,N,p⟩ := project A d hk (by rw [← hs,h.factor]) (h.order 0 (by simp)) (h.order 1 (by simp))
  have hχ (z : K) (hz : z ∈ s) : θ ≠ Check.value (σ z) 257 :=
    fun he => hθ (Finset.mem_image.mpr ⟨z,hz,he.symm⟩)
  have h₀ := hu 0 (by simp [s])
  have h₁ := h₀.phase p (Red.zero _) hh ht (hχ _ (by simp [s]))
  apply not_affine p hG (8*(u 0)^4)⁻¹
  exact fun z hz _ hy => (hu z hz).mark p hy hh ht (hχ z hz) h₀.unit h₁

end J2.Seven360
