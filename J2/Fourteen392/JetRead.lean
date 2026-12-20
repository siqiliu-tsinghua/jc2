module

public import J2.Fourteen392.Jet4
public import J2.Fourteen392.Laws
import J2.Check.Target

/-! # 读取局部消元的线性结果。由 tools/certificates/generate392_jet.py 生成。 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Jet
open Polynomial Check Orbit360 Orbit360.Board

variable {K : Type*} [Field K] [CharZero K] {E G U : Plane K} {F : K[X]}
    {J z p e d : K} {σ : ℕ → K}

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

omit [CharZero K] in
theorem seed_ok (hr : angle (value σ key) = 0) : Holds σ seed := by
  intro f hf
  simp only [seed,List.mem_singleton] at hf
  subst f
  change Check.eval σ [(1,8),(key,16),(key^2,15),(key^3,4),(key^4,2)] = 0
  simp only [Check.eval,value_one,value_pow]
  unfold angle at hr
  push_cast
  linear_combination hr

omit [CharZero K] in
theorem last (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    160*J = angleJ z := by
  have hx := hh.lookup (Board.jac)
  have hlookup : Check.lookup (Board.jac) step18 = (160,[(1,332424),
      (key,318573),
      (key^2,90396),
      (key^3,47142)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_one,
    h.zv,
    h.jv] at hx
  simp only [angleJ]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem first0 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (wDiv 0:K)*entry E 0 1 = wLaw z 1 F.coeff 0 := by
  have hx := hh.lookup (pi 0 1)
  have hlookup : Check.lookup (pi 0 1) step18 = (8,[(1,72),
      (key,45),
      (key^2,12),
      (key^3,6)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_one,
    h.zv,
    h.left 0 (by decide) 1] at hx
  simp only [wDiv,wLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem first1 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (wDiv 1:K)*entry E 1 1 = wLaw z 1 F.coeff 1 := by
  have hx := hh.lookup (pi 1 1)
  have hlookup : Check.lookup (pi 1 1) step18 = (128,[(fi 1,2520),
      (fi 1*key,1575),
      (fi 1*key^2,420),
      (fi 1*key^3,210)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_mul,
    h.zv,
    h.left 1 (by decide) 1,
    h.base 1 (by decide)] at hx
  simp only [wDiv,wLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem ratio0 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (uDiv 0:K)*entry U 0 3 =
      uLaw z 1 F.coeff (fun i => entry E i 1) d 0 := by
  have hx := hh.lookup (ui 0 3)
  have hlookup : Check.lookup (ui 0 3) step18 = (80,[(1,168),
      (key,-87),
      (key^2,12),
      (key^3,-18)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_one,
    h.zv,
    h.first 0 (by decide) 3 (by decide)] at hx
  simp only [uDiv,uLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem ratio1 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (uDiv 1:K)*entry U 1 3 =
      uLaw z 1 F.coeff (fun i => entry E i 1) d 1 := by
  have hx := hh.lookup (ui 1 3)
  have hlookup : Check.lookup (ui 1 3) step18 = (1280,[(fi 1,-3864),
      (fi 1*key,2001),
      (fi 1*key^2,-276),
      (fi 1*key^3,414)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_mul,
    h.zv,
    h.first 1 (by decide) 3 (by decide),
    h.base 1 (by decide)] at hx
  simp only [uDiv,uLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem ratio2 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (uDiv 2:K)*entry U 2 3 =
      uLaw z 1 F.coeff (fun i => entry E i 1) d 2 := by
  have hx := hh.lookup (ui 2 3)
  have hlookup : Check.lookup (ui 2 3) step18 = (143360,[(pi 2 1,-21504),
      (fi 2,-657408),
      (pi 2 1*key,-93184),
      (fi 2*key,1011072),
      (fi 1^2,439656),
      (pi 2 1*key^2,-14336),
      (fi 2*key^2,35328),
      (fi 1^2*key,187971),
      (pi 2 1*key^3,-14336),
      (fi 2*key^3,177408),
      (fi 1^2*key^2,82404),
      (fi 1^2*key^3,19194)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_mul,
    h.zv,
    h.base 1 (by decide),
    h.first 2 (by decide) 3 (by decide),
    h.left 2 (by decide) 1,
    h.base 2 (by decide)] at hx
  simp only [uDiv,uLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem ratio3 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (uDiv 3:K)*entry U 3 3 =
      uLaw z 1 F.coeff (fun i => entry E i 1) d 3 := by
  have hx := hh.lookup (ui 3 3)
  have hlookup : Check.lookup (ui 3 3) step18 = (2293760,[(pi 3 1,-393216),
      (fi 3,-11706368),
      (pi 3 1*key,-1703936),
      (fi 1*pi 2 1,1385472),
      (fi 3*key,17984512),
      (fi 1*fi 2,27569152),
      (pi 3 1*key^2,-262144),
      (fi 1*pi 2 1*key,6003712),
      (fi 3*key^2,626688),
      (fi 1*fi 2*key,-42368768),
      (fi 1^3,-3864280),
      (pi 3 1*key^3,-262144),
      (fi 1*pi 2 1*key^2,923648),
      (fi 3*key^3,3155968),
      (fi 1*fi 2*key^2,-1477632),
      (fi 1^3*key,-24266305),
      (fi 1*pi 2 1*key^3,923648),
      (fi 1*fi 2*key^3,-7434752),
      (fi 1^3*key^2,-3499020),
      (fi 1^3*key^3,-3775870)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_mul,
    h.zv,
    h.base 1 (by decide),
    h.left 2 (by decide) 1,
    h.base 2 (by decide),
    h.first 3 (by decide) 3 (by decide),
    h.left 3 (by decide) 1,
    h.base 3 (by decide)] at hx
  simp only [uDiv,uLaw]
  push_cast at hx ⊢
  linear_combination -hx

omit [CharZero K] in
theorem ratio4 (h : Reads σ E G U (vertical (C d)) 0 F 0 J z p e) (hh : Holds σ step18) :
    (uDiv 4:K)*entry U 4 3 =
      uLaw z 1 F.coeff (fun i => entry E i 1) d 4 := by
  have hx := hh.lookup (ui 4 3)
  have hlookup : Check.lookup (ui 4 3) step18 = (165315870720,[(li 0 0,5189402624),
      (pi 4 1,-33063174144),
      (fi 4,-958832050176),
      (li 0 0*key,8021737472),
      (pi 4 1*key,-143273754624),
      (fi 4*key,1458912559104),
      (fi 1*pi 3 1,117492350976),
      (fi 2*pi 2 1,115721109504),
      (fi 1*fi 3,2279587774464),
      (fi 2^2,1642699948032),
      (li 0 0*key^2,77070336),
      (pi 4 1*key^2,-22042116096),
      (fi 4*key^2,49594761216),
      (fi 1*pi 3 1*key,509133520896),
      (fi 2*pi 2 1*key,501458141184),
      (fi 1^2*pi 2 1,-266129031168),
      (fi 1*fi 3*key,-3474732957696),
      (fi 2^2*key,-3811458613248),
      (fi 1^2*fi 2,-3239250094080),
      (li 0 0*key^3,809238528),
      (pi 4 1*key^3,-22042116096),
      (fi 4*key^3,256239599616),
      (fi 1*pi 3 1*key^2,78328233984),
      (fi 2*pi 2 1*key^2,77147406336),
      (fi 1^2*pi 2 1*key,-1153225801728),
      (fi 1*fi 3*key^2,-118673178624),
      (fi 2^2*key^2,-245949530112),
      (fi 1^2*fi 2*key,3328596311040),
      (fi 1^4,-357700903560),
      (fi 1*pi 3 1*key^3,78328233984),
      (fi 2*pi 2 1*key^3,77147406336),
      (fi 1^2*pi 2 1*key^2,-177419354112),
      (fi 1*fi 3*key^3,-610192687104),
      (fi 2^2*key^3,-648274378752),
      (fi 1^2*fi 2*key^2,-28782673920),
      (fi 1^4*key,5175397211985),
      (fi 1^2*pi 2 1*key^3,-177419354112),
      (fi 1^2*fi 2*key^3,610432542720),
      (fi 1^4*key^2,586739413260),
      (fi 1^4*key^3,834301417950)]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    value_mul,
    h.zv,
    h.base 1 (by decide),
    h.left 2 (by decide) 1,
    h.base 2 (by decide),
    h.left 3 (by decide) 1,
    h.base 3 (by decide),
    h.first 4 (by decide) 3 (by decide),
    h.left 4 (by decide) 1,
    h.base 4 (by decide),
    h.second 0 (by decide) 0 (by decide),
    show entry (vertical (C d)) 0 0 = d by rw [entry,← border_coeff,border_vertical,coeff_C_zero]] at hx
  simp only [uDiv,uLaw]
  push_cast at hx ⊢
  linear_combination -hx

theorem law (hp : Panel E G U J d F) (hl : Lead E G J z p e)
    (hf : F.coeff 0 = 1) :
    LinearJet z J 1 d F.coeff (fun i => entry E i 1) (fun i => entry U i 3) := by
  have h := hp.wiring (vertical (C d)) z p e
  have hs := panel_solution h hp hl hf
  have hh := solved4 hs (seed_ok (by rw [h.zv]; exact hl.root))
  refine ⟨hl.root,last h hh,fun i hi => ?_,fun i hi => ?_⟩
  · interval_cases i
    · exact first0 h hh
    exact first1 h hh
  interval_cases i
  · exact ratio0 h hh
  · exact ratio1 h hh
  · exact ratio2 h hh
  · exact ratio3 h hh
  exact ratio4 h hh

end J2.Fourteen392.Jet
