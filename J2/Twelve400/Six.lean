module

public import J2.Twelve400.Twins

/-! # Detecting a first moment through two conjugate pairs -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

variable {r s : ℕ} {orders : List ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Scene.pass (g : Scene P Q R H f l J m r s orders)
    (hv : Value P (y K^j*Q) 36 1024 i v) (ha : a ≠ 0) (b : K)
    (he : k+m*(j+13) = 2*i) (hs : m*(84+j)+N ≤ 2*1024) :
    AtIndex (MvPolynomial.C a*focus m 2 36 P)
      (y K^j*(MvPolynomial.C b*focus m 2 48 Q)) 36 N k (b/a*v) := by
  have t := g.tie
  rw [← pow_one Q] at hv
  have h := hv.weighted_child (j := k) (M := N) (by decide) t.ap t.bp t.first t.second
    (by rw [mul_add] at he;omega) (by rw [mul_add] at hs;omega)
  rw [pow_one] at h
  rw [mul_left_comm]
  exact h.scale ha b

omit [CharZero K] [IsAlgClosed K] in
theorem Scene.first (g : Scene P Q R H f l J m r s orders)
    (hv : Value P (y K^j*Q) 36 1024 i v) (hn : v ≠ 0)
    (hs : m*(84+j) ≤ 2*1024) : m*(j+13) ≤ 2*i := by
  have t := g.tie
  by_contra! he
  have hh := ((bound_y K (inward m 2)).pow j).mul t.second
  exact hn (hv.early (by decide) t.ap t.bp t.first (n := j+48)
    (hh.mono (by rw [inward_one];push_cast;exact le_of_eq (by ring)))
    (by rw [mul_add] at he; rw [mul_add]; omega) (by rw [mul_add] at hs;rw [mul_add];omega))

theorem six_delay (g : Face 3 4 4 5 12 P Q f J)
    (ho : Orbits f l 2 0) (hl : Opposite.masses l = [6]) (hi : i < 4)
    (hv : AtIndex P (G*Q) 36 256 i v) : v = 0 := by
  obtain ⟨D,T,ht,rfl⟩ := hv
  by_contra hn
  obtain ⟨z,k,U,W,hk,_,he,hp,hw,hn⟩ := ht.pole (by decide) (by omega : i < 256) hn
  rw [g.first,order_pow g.monic.ne_zero] at he
  have hz : z ≠ 0 := by
    intro hu
    rw [hu,ho.order_zero] at he
    omega
  have he' := (Opposite.masses_mem l).mpr ⟨z^2,(root_mem ho.ne).mpr
    (by rw [← ho.order hz];omega), (ho.order hz).symm⟩
  rw [hl,List.mem_singleton] at he'
  rw [he'] at he
  subst k
  have h : Value (center z P) (center z (G*Q)) 18 256 i _ := ⟨_,_,hp,hw,rfl⟩
  rw [map_mul] at h
  obtain ⟨_,_,hs⟩ := twins (g.chart he' (by decide))
  exact hn (h.early (by decide) hs.tie.ap hs.tie.bp hs.tie.first
    (n := 24) (by simpa using (nonpos (center z G) 1 2).mul hs.tie.second) (by omega) (by decide))

theorem Scene.six (g : Scene P Q R H f l J 3 4 5 [6]) : False := by
  have t := g.tie
  obtain ⟨a,b,J',ha,hb,h⟩ := normalized_child g.chart t g.cut g.split
  apply Fourteen400.impossible_of_leading (by decide) (by decide) ?_ g.data g.atOrigin g.light
  intro i j v hv hi hj hk
  constructor
  · rintro rfl ⟨rfl,rfl⟩
    have hw := g.pass hv ha b (k := 4) (N := 256) rfl (by decide)
    rw [mul_zero] at hw
    have hp := (t.first.focus_character (u := 1) t.bp (by decide) (by decide)).scale a
    have hq := (t.second.focus_character (u := 1) t.bp (by decide) (by decide)).scale b
    obtain ⟨z,hz,ho,hh⟩ := hw.recover_one h.first h.monic h.degree (by decide)
      (by decide) (by decide) hp (hq.weight t.bp 1) (a := 1) (by decide) (by decide) g.orbits g.masses
    obtain ⟨_,_,hs⟩ := twins (h.chart ho (by decide))
    rw [pow_one,map_mul _ (y K)] at hh
    exact hs.signal hz (by rw [border_center,border_y,X_comp];simp) hh
  intro he
  by_contra hn
  have hh := g.first hv hn (by omega)
  have hw := g.pass hv ha b (k := 2*i-3*(j+13)) (N := 256) (by omega) (by omega)
  exact mul_ne_zero (div_ne_zero hb ha) hn (six_delay h g.orbits g.masses (by omega) hw)

end J2.Twelve400
