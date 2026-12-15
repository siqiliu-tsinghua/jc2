module

public import J2.Twelve.Terminal

/-! # Descent through the conjugate sixfold and triple centers -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

/-- A single conjugate pair carries the switched test down to
either child, because the two contributions are equal. -/
theorem descend {D c k a d e l N M p : ℕ} (h : Chart P Q 2 3 D c k)
    (t : Tie P Q 2 3 k a 2) (b : Cut 2 3 D c k a 2 d e)
    (s : Split P Q H 2 3 k a 2) (ho : Orbits (GD.unitLeading (col H)) L 2 0)
    (hl : Opposite.masses L = [l]) (ha : 2 ∣ a+1) (hk : 2 ∣ 3*k)
    (hd : d < e*l) (hj : j+(a*0+a*(2*k)*p) = 2*i+a*(3*k-1))
    (hM : a*(3*k)+(a*0+a*(2*k)*p+M) ≤ 2*N)
    (hi : j < M) (he : 0+j ≡ 0*p+1 [MOD 2]) (hv : Value Q (P^p) (3*k) N i 0) :
    ∃ U V : Plane K, Chart U V 2 3 d e l ∧ Value V (U^p) (3*l) M j 0 := by
  obtain ⟨α,β,J,_,hβ,g⟩ := normalized_child h t b s
  have hh : Value Q (y K^0*P^p) (3*k) N i 0 := by simpa using hv
  have hw := (hh.weighted_child (Nat.mul_pos (by decide) h.kp)
    t.ap t.bp t.second t.first hj hM).normalize_child hβ α
  rw [pow_zero,one_mul] at hw
  have hp := (t.first.focus_character t.bp ha (dvd_mul_right 2 k)).scale α
  have hq := (t.second.focus_character t.bp ha hk).scale β
  obtain ⟨z,hz,hz',hv'⟩ := hw.recover_one g.second g.monic g.degree (by decide)
    h.kp hi hq (hp.pow p) (a := 1) (by decide) he ho hl
  rw [map_pow] at hv'
  exact ⟨_,_,g.chart hz' hd,hv'⟩

theorem six (h : Chart P Q 2 3 28 7 6) (hv : Value Q (P^7) 18 512 311 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 28) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 28 7 28 0 1 6 = [⟨7,2,14,7,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  obtain ⟨A,B,hc,hv'⟩ := descend g t c s ho hl (by decide) (by decide)
    (by decide) (j := 153) rfl (M := 256) (by decide) (by decide) (by decide)
    (swap_path path (by decide) hv)
  exact terminal hc hv'

end J2.Twelve
