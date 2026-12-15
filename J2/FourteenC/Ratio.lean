module

public import J2.Fourteen.Levels

/-! # Projecting the square relation onto the first negative row -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {a b c d e t z : R}

/-- The corrections after using the first negative row. -/
structure Corrections (w : R[X]) (b d c : R) : Prop where
  first : 19*response w 4*b = 343*w.coeff 4*b₁ w
  next : 19*response w 4*d = 343*w.coeff 4*b₀ w
  last : 19*response w 4*c = 343*b₂ w

structure Adjusted (w : R[X]) (y b d c : R) : Prop where
  first : 2394*y^2-1596*w.coeff 1*y+a₁ w-b = 0
  next : 1596*w.coeff 1*y^2-3192*w.coeff 2*y+a₀ w-d = 0
  last : 6384*w.coeff 4*y+a₂ w-w.coeff 4*c = 0

variable {S : Type*} [CommRing S]

theorem Corrections.map (φ : R →+* S) (h : Corrections w b d c) :
    Corrections (w.map φ) (φ b) (φ d) (φ c) := by
  obtain ⟨e₁,e₀,e₂⟩ := h
  constructor
  · simpa only [response_map,coeff_map,b₁_map,map_mul,map_ofNat] using congrArg φ e₁
  · simpa only [response_map,coeff_map,b₀_map,map_mul,map_ofNat] using congrArg φ e₀
  · simpa only [response_map,b₂_map,map_mul,map_ofNat] using congrArg φ e₂

theorem Adjusted.map (φ : R →+* S) (h : Adjusted w a b d c) :
    Adjusted (w.map φ) (φ a) (φ b) (φ d) (φ c) := by
  obtain ⟨e₁,e₀,e₂⟩ := h
  constructor
  · simpa [map_ofNat] using congrArg φ e₁
  · simpa [map_ofNat] using congrArg φ e₀
  · simpa [map_ofNat] using congrArg φ e₂

theorem Adjusted.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Adjusted (w.map φ) (φ a) (φ b) (φ d) (φ c)) : Adjusted w a b d c := by
  obtain ⟨e₁,e₀,e₂⟩ := h
  constructor <;> apply hi
  · simpa [map_ofNat] using e₁
  · simpa [map_ofNat] using e₀
  · simpa [map_ofNat] using e₂

section
variable {L : Type*} [Field L] {p : L[X]} {B D H x y N u : L}

theorem transform (hc : Corrections p B D H) (hr : 19*response p 4 ≠ 0)
    (h : Band p x y N u) :
    2394*N-1596*p.coeff 1*y+(a₁ p-B)*x = 0 ∧
    1596*p.coeff 1*N-3192*p.coeff 2*y+(a₀ p-D)*x = 0 ∧
    6384*p.coeff 4*y+(a₂ p-p.coeff 4*H)*x = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ hr
  · linear_combination 19*response p 4*h.one - b₁ p*h.minus - x*hc.first
  · linear_combination 19*response p 4*h.zero - b₀ p*h.minus - x*hc.next
  · linear_combination 19*response p 4*h.last - b₂ p*h.minus - p.coeff 4*x*hc.last

end

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable {W : O[X]} [CharP (ResidueField O) 5]

theorem adjust (ht : Test (W.map O.subtype)) (hc : Corrections W b d c)
    (hr : response W 4 ≠ 0) (hp : IsUnit (W.coeff 1^2-3*W.coeff 2)) :
    ∃ y : O, Adjusted W y b d c := by
  obtain ⟨X,Y,N,T,hT,h⟩ := ht
  have hr' : 19*response (W.map O.subtype) 4 ≠ 0 := by
    rw [response_map,← map_ofNat O.subtype,← map_mul,Ne,map_eq_zero_iff _ O.subtype_injective]
    exact mul_ne_zero (show IsUnit (19:O) by simpa using number_unit O (n:=19) (by decide)).ne_zero hr
  have hX : X ≠ 0 := by
    intro hx
    have he := h.minus
    rw [hx,mul_zero,zero_add] at he
    exact mul_ne_zero hr' hT he
  obtain ⟨e₁,e₀,e₂⟩ := transform (hc.map O.subtype) hr' h
  let l := 1596^2*(W.coeff 1^2-3*W.coeff 2)
  let q := 2394*(a₀ W-d)-1596*W.coeff 1*(a₁ W-b)
  have hl : IsUnit l :=
    ((show IsUnit (1596:O) by simpa using number_unit O (n:=1596) (by decide)).pow 2).mul hp
  have he : O.subtype l*Y+O.subtype q*X = 0 := by
    simp only [coeff_map,a₀_map,a₁_map] at e₁ e₀
    simp only [l,q,map_mul,map_sub,map_pow,map_ofNat]
    linear_combination 2394*e₀-1596*O.subtype (W.coeff 1)*e₁
  obtain ⟨y,hy⟩ := solve_over hl.ne_zero (a:=1) (b:=q) (by rw [mul_one];exact hl.dvd) he
  rw [one_mul] at hy
  have hn : N = O.subtype y^2*X := by
    apply mul_left_cancel₀ hX
    rw [h.square,hy]
    ring
  rw [hy,hn] at e₁ e₀
  rw [hy] at e₂
  refine ⟨y,Adjusted.of_map O.subtype O.subtype_injective ?_⟩
  constructor <;> apply mul_right_cancel₀ hX
  · linear_combination e₁
  · linear_combination e₀
  · linear_combination e₂

end J2.FourteenC
