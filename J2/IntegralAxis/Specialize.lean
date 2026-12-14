module

public import J2.IntegralAxis.Homogeneous

/-! # Reduction of the cubic response with weighted projective normalization -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD Good

universe vK
variable {K : Type vK} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial
variable {E : Type*} [Field E] {O : ValuationSubring K} {F₀ : Polynomial O}

theorem weighted_law [IsAlgClosed K] (ρ : O →+* E)
    (hn : a ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0) (he : X^q ∣ law k s u a b c (F₀.map O.subtype)) :
    ∃ s u a b c : E, (a ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      X^q ∣ law k s u a b c (F₀.map ρ) := by
  let x : Fin 5 → K := ![a,s,u,b,c]
  let y : Fin 5 → ℕ := ![3,1,1,3,3]
  have hx : ∃ i, x i ≠ 0 := by
    rcases hn with hn|hn|hn
    · exact ⟨0,hn⟩
    · exact ⟨1,hn⟩
    · exact ⟨2,hn⟩
  obtain ⟨d,_,hd,i,hi⟩ := weighted O x y (by decide) hx
  let z (j : Fin 5) : O := ⟨x j*d^(y j),hd j⟩
  have hz : ρ (z i) = 1 := by
    have ht : z i = 1 := Subtype.ext hi
    rw [ht,map_one]
  refine ⟨ρ (z 1),ρ (z 2),ρ (z 0),ρ (z 3),ρ (z 4),?_,?_⟩
  · by_contra! hf
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf
    fin_cases i <;> simp_all only [Fin.reduceFinMk,zero_ne_one]
  let L := law k (z 1) (z 2) (z 0) (z 3) (z 4) F₀
  have hL : X^q ∣ L.map O.subtype := by
    unfold L
    rw [law_map]
    change X^q ∣ law k (s*d^1) (u*d^1) (a*d^3) (b*d^3) (c*d^3) _
    rw [pow_one,law_scale]
    exact dvd_mul_of_dvd_right he _
  have h : Agree q L 0 := by
    apply Agree.of_map O.subtype O.subtype_injective
    rw [Agree,Polynomial.map_zero,sub_zero]
    exact hL
  have hl := h.map ρ
  unfold L at hl
  rw [Agree,law_map,Polynomial.map_zero,sub_zero] at hl
  exact hl

structure Reduced (k : ℕ) (s u a b c : K) (f g φ : Polynomial K) : Prop extends Root k f g φ where
  nonzero : a ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  action : Agree (2*k+2) (X*cubeFlow k s u φ) (RHS k a b c φ)

variable [IsAlgClosed K] [CharZero K]

theorem HasLayout.specialize [CharP E p] [IsAlgClosed E] (h : HasLayout K k)
    (hk : 0 < k) (hp : 12*k < p) (ρ : O →+* E) :
    ∃ (s u a b c : E) (f g φ : Polynomial E), Reduced k s u a b c f g φ := by
  obtain ⟨s,u,j,a,b,c,f,g,φ,hg,hj,ht,hn,he⟩ := h.root
  obtain ⟨r,P₁,P₂,P₃,hr,hφ,hr'⟩ := hg.specialize hk hp hj ht ρ
  have hl : X^(2*k+2) ∣ law k s (u*r) (a/r) b (c*r) (Good.dilate r φ) := by
    have hx : Agree (2*k+2) (law k s u a b c φ) 0 := by
      rw [Agree,sub_zero]; exact he
    have hy : Agree (2*k+2) (Good.dilate r (law k s u a b c φ)) (Good.dilate r 0) :=
      agree_stretch hx r
    rw [Agree,law_dilate hr,map_zero,sub_zero,xpow_cancel (by rw [eval_C]; exact hr)] at hy
    exact hy
  have hn' : a/r ≠ 0 ∨ s ≠ 0 ∨ u*r ≠ 0 := by
    exact hn.imp (fun ha => div_ne_zero ha hr) (Or.imp_right (fun hu => mul_ne_zero hu hr))
  obtain ⟨s',u',a',b',c',h₁,h₂⟩ := weighted_law ρ hn'
    ((law_congr (hφ.lower (by omega : 2*k+2 ≤ 7*k-1)) k s (u*r) (a/r) b (c*r)).dvd hl)
  exact ⟨_,_,_,_,_,_,_,_,hr',h₁,h₂⟩

open IsLocalRing

theorem HasLayout.exclude (h : HasLayout K k) (hk : 0 < k) (hp : 12*k < p) (hprime : Nat.Prime p)
    (test : ∀ {E : Type vK} [Field E] [IsAlgClosed E] [CharP E p]
      {s u a b c : E} {f g φ : Polynomial E}, Reduced k s u a b c f g φ → False) : False := by
  obtain ⟨O,hO⟩ := over_prime K hprime
  let L := AlgebraicClosure (ResidueField O)
  let ρ := (algebraMap (ResidueField O) L).comp (residue O)
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := h.specialize hk hp ρ
  exact test hh

end J2.IntegralAxis
