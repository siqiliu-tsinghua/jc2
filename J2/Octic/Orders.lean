module

public import J2.Octic.Translate

/-! # Separating the two remainder values and the two first derivatives -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial Residue

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K}
  {a b c d e l s w : Polynomial K}

variable {u v r t : Polynomial K}

theorem separate {m : ℕ} (hw : (v-u).eval 0 ≠ 0) (h₀ : X^m ∣ c+e*u)
    (h₁ : X^m ∣ c+e*v) : X^m ∣ c ∧ X^m ∣ e := by
  have he : X^m ∣ e := (GD.xpow_cancel hw).mp (by
    rw [show (v-u)*e = (c+e*v)-(c+e*u) by ring]
    exact dvd_sub h₁ h₀)
  exact ⟨(dvd_add_left (dvd_mul_of_dvd_left he _)).mp h₀,he⟩

theorem merge {p q : Polynomial K}
    (g₀ : Values r p (b+d*u) (c+e*u) e 4 4 7)
    (g₁ : Values t q (b+d*v) (c+e*v) e 3 2 4)
    (hu : X^3 ∣ u) (hw : (v-u).eval 0 ≠ 0) :
    X^4 ∣ b ∧ X^7 ∣ c ∧ X^2 ∣ d ∧ X^4 ∣ e := by
  have h₀ : X^2 ∣ e := (separate hw
    (g₀.const 2 (by decide) ⟨0,by decide,by simp⟩)
    (g₁.const 2 (by decide) ⟨0,by decide,by simp⟩)).2
  have ht : X^2 ∣ b+d*u := (GD.xpow_cancel g₀.unit).mp (by
    rw [mul_comm]; exact (dvd_add_left h₀).mp ((pow_dvd_pow _ (by decide : 2 ≤ 4)).trans g₀.linear))
  have ht' : X^2 ∣ b+d*v := (GD.xpow_cancel g₁.unit).mp (by
    rw [mul_comm]; exact (dvd_add_left h₀).mp g₁.linear)
  have hd := (separate hw ht ht').2
  have he := (separate hw (g₀.const 4 (by decide) ⟨2,by decide,ht⟩)
    (g₁.const 4 (by decide) ⟨2,by decide,ht'⟩)).2
  have hb : X^4 ∣ b+d*u := (GD.xpow_cancel g₀.unit).mp (by
    rw [mul_comm]; exact (dvd_add_left he).mp g₀.linear)
  have hl : X^5 ∣ d*u := by rw [show 5 = 2+3 by rfl,pow_add]; exact mul_dvd_mul hd hu
  have hc := g₀.const 7 le_rfl ⟨4,by decide,hb⟩
  have hv : X^7 ∣ e*u := by rw [show 7 = 4+3 by rfl,pow_add]; exact mul_dvd_mul he hu
  exact ⟨(dvd_add_left ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans hl)).mp hb,
    (dvd_add_left hv).mp hc,hd,he⟩

variable [CharZero K] [IsAlgClosed K]

theorem orders (h : Normal P Q) :
    ∃ S z a b c d e, z ≠ (0:K) ∧ border S = X*(X-C z) ∧ Bound (dir 1 2) S 4 ∧
      Division P S a b c d e ∧ X^4 ∣ b ∧ X^7 ∣ c ∧ X^2 ∣ d ∧ X^4 ∣ e := by
  obtain ⟨S,z,hz,he,hs,hd,hp,hq⟩ := lift h
  obtain ⟨hm,l,s,hS,hl,hs'⟩ := quadratic hs he
  obtain ⟨a,b,c,d,e,g⟩ := divide h.left.high hs hm hd
  refine ⟨S,z,a,b,c,d,e,hz,he,hs,g,?_⟩
  obtain ⟨δ,hδ⟩ := h.deep
  let u := C δ * X^3
  have hu : u.eval 0 = 0 := by simp [u]
  have hu' : Bound (inward 11 3) (atRoot u P) (-44) := by
    simpa [atRoot,u,shiftY] using hδ
  obtain ⟨v,hv,hv'⟩ := arc h.toRaw hz hp hq
  have hr : (l+2*v).eval 0 ≠ 0 := by
    rw [eval_add,eval_mul,eval_ofNat,hl,hv,show -z+2*z = z by ring]; exact hz
  have ht : (s+l*v+v^2).eval 0 = 0 := by simp [hl,hv,hs',sq]
  refine merge (u := u) (v := v) (r := l+2*u) (t := l+2*v)
    (p := s+l*u+u^2) (q := s+l*v+v^2) ?_ ?_ (by exact dvd_mul_left _ _) (by simp [hu,hv,hz])
  · exact values (k := 4) (m := 4) (n := 7) (by simp [hu,hl,hz]) (by simp [hu,hs']) (g.shift u) (shift_quad hS u)
      (order (m := 3) hu' (by intro k hk; omega)) (order (m := 3) hu' (by intro k hk; omega))
      (order (m := 3) hu' (by intro k hk; omega)) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact values (k := 3) (m := 2) (n := 4) hr ht (g.shift v) (shift_quad hS v)
      (order (m := 4) hv' (by intro k hk; omega)) (order (m := 4) hv' (by intro k hk; omega))
      (order (m := 4) hv' (by intro k hk; omega)) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end J2.Octic
