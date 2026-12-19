module

public import J2.ThreeEightyFour.TwelveSquare

/-! # Support and degree of the common expansion in the integral chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T W : Plane K} {F : ℕ → Plane K → Plane K → Plane K}

omit [IsAlgClosed K] [CharZero K] in
private theorem descend_square (hp : zoom 1 1 (center z P) = x K^24*U)
    (hq : zoom 1 1 (center z Q) = x K^36*V)
    (ht : zoom 1 1 (center z H) = x K^30*T)
    (he : H^2 - MvPolynomial.C a*(P*Q) - MvPolynomial.C b*(x K^8*(P*H)) = x K^16*W) :
    zoom 1 1 (center z W) = x K^44*(T^2 - MvPolynomial.C a*(U*V) -
      MvPolynomial.C b*(x K^2*(U*T))) := by
  let S := (zoom (K := K) 1 1).comp (center z)
  have hx : S (x K) = x K := by simp [S,zoom,center]
  have hc (c : K) : S (MvPolynomial.C c) = MvPolynomial.C c := by simp [S,zoom,center]
  change S P = _ at hp
  change S Q = _ at hq
  change S H = _ at ht
  change S W = _
  have hh := congrArg S he
  simp only [map_sub,map_mul,map_pow,hc,hx,hp,hq,ht] at hh
  apply mul_left_cancel₀ (pow_ne_zero 16 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  rw [← hh]
  ring

omit [IsAlgClosed K] [CharZero K] in
private theorem rescale (e : Expansion 2 3 F) (ha : a ≠ 0) (hb : b ≠ 0) (he : b^2 = a^3) :
    ∃ G, Expansion 2 3 G ∧ G 4 (MvPolynomial.C a*U) (MvPolynomial.C b*V) =
      MvPolynomial.C (b^2)*F 4 U V := by
  induction e with
  | base =>
    refine ⟨_,.base,?_⟩
    simp only [mul_pow,← map_pow,he,mul_sub]
  | @sub F u v k _ hk h c ih =>
    obtain ⟨G,eg,hg⟩ := ih
    refine ⟨_,eg.sub hk h (b^2*c/(a^u*b^v)),?_⟩
    dsimp only
    rw [hg,mul_pow,mul_pow,← map_pow,← map_pow,mul_sub]
    congr 1
    have eq : MvPolynomial.C (b^2*c/(a^u*b^v)) * MvPolynomial.C (a^u) * MvPolynomial.C (b^v) =
        (MvPolynomial.C (b^2) * MvPolynomial.C c : Plane K) := by
      rw [← map_mul,← map_mul,← map_mul]
      congr 1
      field_simp
    linear_combination x K^(k*4)*U^u*V^v*eq

omit [IsAlgClosed K] [CharZero K] in
private theorem scales (e : Expansion 2 3 F) (hF : border (F 4 U V) = 0)
    (hp : border (MvPolynomial.C a*U) = f^2)
    (hq : border (MvPolynomial.C b*V) = f^3) (hf : f ≠ 0) : b^2 = a^3 := by
  have he : border (F 4 U V) = border V^2-border U^3 := by
    clear hF
    induction e with
    | base => simp only [map_sub,map_pow]
    | sub _ hk _ _ ih =>
      rw [map_sub,ih,map_mul,map_mul,map_pow,border_x,zero_pow (by positivity),zero_mul,
        mul_zero,sub_zero]
  rw [hF,eq_comm,sub_eq_zero] at he
  rw [map_mul,border_C] at hp hq
  have hv : border V ≠ 0 := right_ne_zero_of_mul (hq.symm ▸ pow_ne_zero 3 hf)
  apply C_injective (R := K)
  apply mul_right_cancel₀ (pow_ne_zero 2 hv)
  rw [map_pow,map_pow,← mul_pow,hq,he,← mul_pow,hp]
  ring

/-- The two columns over the child and the squared remainder inherited from above. -/
structure Lift (P Q : Plane K) : Prop where
  witness : ∃ F H a b, Expansion 2 3 F ∧ F 4 P Q = x K^14*H ∧
    (border H).natDegree = 30 ∧
    ∀ i, (coeffX (H^2 - MvPolynomial.C a*(P*Q) -
      MvPolynomial.C b*(x K^2*(P*H))) i).natDegree ≤ 44+i

omit [IsAlgClosed K] [CharZero K] in
private theorem lift_of_raw (e : Expansion 2 3 F)
    (hF : F 4 U V = x K^14*T) (hd : (border T).natDegree = 30)
    {c d : K} (hw : zoom 1 1 W = x K^44*(T^2 - MvPolynomial.C c*(U*V) -
      MvPolynomial.C d*(x K^2*(U*T))))
    (hp : border (MvPolynomial.C a*U) = f^2)
    (hq : border (MvPolynomial.C b*V) = f^3) (hf : f ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lift (MvPolynomial.C a*U) (MvPolynomial.C b*V) := by
  have hs := scales e (by rw [hF,map_mul,map_pow,border_x,zero_pow (by decide),zero_mul]) hp hq hf
  obtain ⟨F',e',he⟩ := rescale (U := U) (V := V) e ha hb hs
  refine ⟨F',MvPolynomial.C (b^2)*T,b^4*c/(a*b),b^2*d/a,e',?_,?_,?_⟩
  · rw [he,hF,mul_left_comm]
  · rw [map_mul,border_C,natDegree_C_mul (pow_ne_zero _ hb),hd]
  intro i
  have h₁ : MvPolynomial.C (b^4*c/(a*b))*MvPolynomial.C a*MvPolynomial.C b =
      (MvPolynomial.C (b^4)*MvPolynomial.C c : Plane K) := by
    rw [← map_mul,← map_mul,← map_mul]
    congr 1
    field_simp
  have h₂ : MvPolynomial.C (b^2*d/a)*MvPolynomial.C a*MvPolynomial.C (b^2) =
      (MvPolynomial.C (b^4)*MvPolynomial.C d : Plane K) := by
    rw [← map_mul,← map_mul,← map_mul]
    congr 1
    field_simp
  have hh := zoom_degree (MvPolynomial.C (b^4)*W) (44+i)
  rw [map_mul,show zoom 1 1 (MvPolynomial.C (b^4)) = MvPolynomial.C (b^4) by simp [zoom],
    hw,mul_left_comm,coeffX_pad] at hh
  convert hh using 3
  rw [mul_pow,← map_pow,← pow_mul]
  linear_combination -U*V*h₁ - x K^2*U*T*h₂

theorem extract (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hp : zoom 1 1 (center z P) = x K^24*U)
    (hq : zoom 1 1 (center z Q) = x K^36*V)
    (raw : CommonRow.Column 2 3 4 14 U V L) (hd : L.natDegree = 12)
    (cp : border (MvPolynomial.C a*U) = L^2)
    (cq : border (MvPolynomial.C b*V) = L^3) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lift (MvPolynomial.C a*U) (MvPolynomial.C b*V) := by
  obtain ⟨F,H,c,d,e,hg,hF,hl,W,hw⟩ := tighten h h₀
  obtain ⟨i,g,hi⟩ := raw.exists_first e
  have he := raw.law e hi
  have hv : zoom 1 1 (F 16 (center z P) (center z Q)) = x K^72 * F 4 U V :=
    e.zoom (m := 12) (by decide) hp hq
  obtain ⟨_,heq⟩ := transport (t := 2*3) (by decide) (by decide) hz hd (e.center hg z)
    hi hv hl he
  have ie : i = 14 := by have := heq (by decide); omega
  subst i
  obtain ⟨T,ht,rfl⟩ := hi.eq
  have hd' : (border T).natDegree = 30 := by
    have hh := he.degree
    rw [hd] at hh
    omega
  have hzH : zoom 1 1 (center z H) = x K^30*T := by
    rw [center,e.move,hF,map_mul,map_pow,subst_x,map_mul,map_pow,ht,
      show zoom 1 1 (x K) = x K by simp [zoom]] at hv
    apply mul_left_cancel₀ (pow_ne_zero 56 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
    rw [center,hv,← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact lift_of_raw e ht hd' (descend_square hp hq hzH hw) cp cq raw.ne ha hb

theorem Attached.lift (h : Attached U V) (g : Column U V L J) : Lift U V := by
  obtain ⟨P,Q,f,c,z,a,b,e,_,_,hz,h₀,t,ha,hb,rfl,rfl⟩ := h.parent
  refine extract e hz h₀ (U := focus 1 1 24 (center z P)) (V := focus 1 1 36 (center z Q))
    (zoom_eq t.first) (zoom_eq t.second) ?_ g.degree g.first g.second ha hb
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (group L 3).card from
    lt_of_lt_of_le (by decide) g.count.1)
  have hr := (mem_group (by decide : 0 < 3)).mp hw
  refine ⟨by decide,by decide,by decide,g.monic.ne_zero,⟨w,by omega,by rw [hr,g.degree];decide⟩,
    ⟨a⁻¹,inv_ne_zero ha,?_⟩,⟨b⁻¹,inv_ne_zero hb,?_⟩,⟨(a*b)⁻¹*J,by have := g.jn; positivity,?_⟩⟩
  · rw [← g.first,map_mul,border_C,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  · rw [← g.second,map_mul,border_C,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  have hj := g.equation
  rw [localJac_scale] at hj
  rw [map_mul,mul_assoc,← hj,← mul_assoc,← map_mul,inv_mul_cancel₀ (mul_ne_zero ha hb),
    map_one,one_mul]

end J2.ThreeEightyFour.Twelve
