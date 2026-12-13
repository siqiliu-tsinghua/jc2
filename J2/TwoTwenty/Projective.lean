module

public import J2.TwoTwenty.Model

/-! # A projective scale that survives reduction at a valuation ring -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {p : Coords K} {F G U : Polynomial A}

theorem Coords.active.normalize [IsAlgClosed K] (hp : p.active) (φ : A →+* E) :
    ∃ (d : K) (q : Coords A), q.map A.subtype = p.scale d ∧ (q.map φ).active := by
  let x : Fin 7 → K := ![p.m,p.u,p.y,p.c,p.l,p.A,p.w]
  have hn : ∃ i, x i ≠ 0 := by
    rcases hp with hm|hu|hy|hc|hl|ha|hw
    · exact ⟨0,hm⟩
    · exact ⟨1,hu⟩
    · exact ⟨2,hy⟩
    · exact ⟨3,hc⟩
    · exact ⟨4,hl⟩
    · exact ⟨5,ha⟩
    · exact ⟨6,hw⟩
  obtain ⟨d,_,hi,j,hj⟩ := Good.weighted A x (fun _ => 1) (fun _ => Nat.one_pos) hn
  simp only [pow_one] at hi hj
  let y (i : Fin 7) : A := ⟨x i*d,hi i⟩
  refine ⟨d,⟨y 0,y 1,y 2,y 3,y 4,y 5,y 6⟩,?_,?_⟩
  · have he (i : Fin 7) : A.subtype (y i) = d*x i := mul_comm ..
    simp only [Coords.map,Coords.scale,he]
    rfl
  · have he : φ (y j) ≠ 0 := by
      rw [show y j = 1 from Subtype.ext hj,map_one]
      exact one_ne_zero
    simp only [Coords.active,Coords.map]
    fin_cases j <;> tauto

theorem lift_ratio [CharZero K] (φ : A →+* E) [IsLocalHom φ] (a b : ℕ) (r : E)
    (hb : (b:E) ≠ 0) (he : (b:E)*r = a) :
    ∃ x : A, A.subtype x = (a:K)/b ∧ φ x = r := by
  have hu : IsUnit (b:A) := isUnit_of_map_unit φ _ (isUnit_iff_ne_zero.mpr (by rwa [map_natCast]))
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
  have hx : (b:A)*(u*a) = a := by rw [← mul_assoc,hu,one_mul]
  refine ⟨u*a,?_,?_⟩
  · have hh := congrArg A.subtype hx
    rw [map_mul,map_natCast,map_natCast] at hh
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by intro h; simp [h] at hb)),mul_comm]
    exact hh
  · apply mul_left_cancel₀ hb
    rw [he,← map_natCast φ b,← map_mul,hx,map_natCast]

def Possible (k h : ℕ → E) : Prop :=
  ∃ p : Coords E, p.active ∧ System 5 20 k h p

theorem Possible.turn {k h : ℕ → E} (hs : Possible k h) {a : E} (ha : a ≠ 0) :
    Possible (weights a k) (weights a h) := by
  obtain ⟨p,hp,hw⟩ := hs
  exact ⟨_,hp.turn ha,hw.turn ha⟩

theorem Possible.congr {k h k' h' : ℕ → E} (hs : Possible k h)
    (hk : ∀ i < 10, k i = k' i) (hh : ∀ i, 23 ≤ i → i < 31 → h i = h' i) :
    Possible k' h' := by
  obtain ⟨p,hp,hw⟩ := hs
  exact ⟨_,hp,hw.congr hk hh⟩

variable [IsAlgClosed K] [CharZero K] [CharP E 31]

theorem System.reduce (φ : A →+* E) [IsLocalHom φ] {W : Polynomial A}
    (hs : System (3/13) (9/2) (U.map A.subtype).coeff (W.map A.subtype).coeff p)
    (hp : p.active) : Possible (U.map φ).coeff (W.map φ).coeff := by
  have hx : (31:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 31
  obtain ⟨n,hn,h₁⟩ := lift_ratio φ 3 13 5 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination 2*hx)
  obtain ⟨v,hv,h₂⟩ := lift_ratio φ 9 2 20 (Good.natCast_nonzero (by decide) (by decide))
    (by push_cast; linear_combination hx)
  obtain ⟨d,q,hq,hy⟩ := hp.normalize φ
  have ht : System n v U.coeff W.coeff q := by
    apply System.of_map A.subtype A.subtype_injective
    rw [hq,hn,hv]
    push_cast
    exact (hs.scale d).congr (fun i _ => coeff_map ..) (fun i _ _ => coeff_map ..)
  have hr := ht.map φ
  rw [h₁,h₂] at hr
  exact ⟨_,hy,hr.congr (fun i _ => (coeff_map ..).symm) (fun i _ _ => (coeff_map ..).symm)⟩

theorem Model.reduce (hm : Model A F G U) (φ : A →+* E) [IsLocalHom φ] :
    Possible (U.map φ).coeff ((U.map φ)^5).coeff := by
  obtain ⟨p,hp,hs⟩ := hm.rows
  rw [← Polynomial.map_pow] at hs ⊢
  exact hs.reduce φ hp

theorem Model.reweight (hm : Model A F G U) (φ : A →+* E) [IsLocalHom φ]
    {d : K} (hd : d ≠ 0) {W : Polynomial A}
    (hw : ∀ i, 23 ≤ i → i < 31 → (W.map A.subtype).coeff i =
      d*((U.map A.subtype)^5).coeff i) : Possible (U.map φ).coeff (W.map φ).coeff := by
  obtain ⟨p,hp,hs⟩ := hm.rows
  have hy : Coords.active {p with l := p.l/d} := by
    simpa [Coords.active,hd] using hp
  apply System.reduce φ _ hy
  refine hs.replace_tail ?_
  intro i hi hj
  rw [hw i hi hj,← mul_assoc,div_mul_cancel₀ _ hd]

end J2.TwoTwenty
