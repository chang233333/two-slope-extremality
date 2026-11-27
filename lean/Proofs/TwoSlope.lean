import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace InfiniteGroup

noncomputable section

/-- A list represents the multiset of the nonnegative integer multiplicities. -/
def Feasible (f : ℝ) (xs : List ℝ) : Prop :=
  ∃ z : ℤ, xs.sum = f + (z : ℝ)

def Valid (f : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ xs, Feasible f xs → 1 ≤ (xs.map g).sum

def Minimal (f : ℝ) (g : ℝ → ℝ) : Prop :=
  Valid f g ∧ ∀ h, Valid f h → (∀ x, h x ≤ g x) → h = g

def Extreme (f : ℝ) (g : ℝ → ℝ) : Prop :=
  Valid f g ∧ ∀ u v, Valid f u → Valid f v →
    (∀ x, g x = (u x + v x) / 2) → u = g ∧ v = g

private def Subadditive (g : ℝ → ℝ) : Prop :=
  ∀ x y, g (x + y) ≤ g x + g y

abbrev LocallyAC (g : ℝ → ℝ) : Prop :=
  ∀ a b, AbsolutelyContinuousOnInterval g a b

private theorem valid_replace {f : ℝ} {g : ℝ → ℝ} (hg : Valid f g)
    (parts : ℝ → List ℝ) (hparts : ∀ x, ∃ k : ℤ, (parts x).sum = x + (k : ℝ)) :
    Valid f (fun x => ((parts x).map g).sum) := by
  refine ⟨fun x => List.sum_nonneg (by simpa using fun t (_ : t ∈ parts x) => hg.1 t), ?_⟩
  have sum_parts (xs : List ℝ) : ∃ k : ℤ, (xs.flatMap parts).sum = xs.sum + (k : ℝ) := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨a, ha⟩ := hparts x
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + b, by simp [List.sum_append, ha, hb]; ring⟩
  have eval_parts (xs : List ℝ) :
      ((xs.flatMap parts).map g).sum = (xs.map (fun x => ((parts x).map g).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.sum_append, ih]
  intro xs hxs
  obtain ⟨z, hz⟩ := hxs
  obtain ⟨k, hk⟩ := sum_parts xs
  rw [← eval_parts]
  exact hg.2 _ ⟨z + k, by rw [hk, hz]; push_cast; ring⟩

private theorem Minimal.subadditive {f : ℝ} {g : ℝ → ℝ} (hg : Minimal f g) :
    Subadditive g := by
  intro x y
  by_contra! h
  let parts (t : ℝ) := if t = x + y then [x, y] else [t]
  have hs : ∀ t, ∃ k : ℤ, (parts t).sum = t + (k : ℝ) := by
    intro t
    by_cases ht : t = x + y
    · exact ⟨0, by simp [parts, ht]⟩
    · exact ⟨0, by simp [parts, ht]⟩
  have hle : ∀ t, ((parts t).map g).sum ≤ g t := by
    intro t
    by_cases ht : t = x + y
    · simpa [parts, ht] using h.le
    · simp [parts, ht]
  have he := congrFun (hg.2 _ (valid_replace hg.1 parts hs) hle) (x + y)
  simp [parts] at he
  linarith

private theorem Minimal.int_eq_zero {f : ℝ} {g : ℝ → ℝ} (hg : Minimal f g) (z : ℤ) :
    g (z : ℝ) = 0 := by
  let parts (t : ℝ) := if t = (z : ℝ) then [] else [t]
  have hs : ∀ t, ∃ k : ℤ, (parts t).sum = t + (k : ℝ) := by
    intro t
    by_cases ht : t = (z : ℝ)
    · exact ⟨-z, by simp [parts, ht]⟩
    · exact ⟨0, by simp [parts, ht]⟩
  have hle : ∀ t, ((parts t).map g).sum ≤ g t := by
    intro t
    by_cases ht : t = (z : ℝ)
    · simpa [parts, ht] using hg.1.1 t
    · simp [parts, ht]
  have he := congrFun (hg.2 _ (valid_replace hg.1 parts hs) hle) (z : ℝ)
  simpa [parts] using he.symm

private theorem Minimal.target_eq_one {f : ℝ} {g : ℝ → ℝ} (hg : Minimal f g) :
    g f = 1 := by
  have hgf : 1 ≤ g f := by
    simpa using hg.1.2 [f] ⟨0, by simp⟩
  let h (t : ℝ) := if t = f then 1 else g t
  have hh : ∀ t, 0 ≤ h t := by
    intro t
    by_cases ht : t = f <;> simp [h, ht, hg.1.1]
  have hsum (xs : List ℝ) (hx : f ∈ xs) : 1 ≤ (xs.map h).sum := by
    induction xs with
    | nil => simp at hx
    | cons x xs ih =>
      have hs : 0 ≤ (xs.map h).sum := List.sum_nonneg (by simpa using fun t (_ : t ∈ xs) => hh t)
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa [h] using hs
      · simpa only [List.map_cons, List.sum_cons] using
          (show 1 ≤ h x + (xs.map h).sum from by linarith [ih hx, hh x])
  have hhg (xs : List ℝ) (hx : f ∉ xs) : xs.map h = xs.map g := by
    apply List.map_congr_left
    intro t ht
    have htf : t ≠ f := fun e => hx (e ▸ ht)
    simp [h, htf]
  have hv : Valid f h := by
    refine ⟨hh, fun xs hxs => ?_⟩
    by_cases hx : f ∈ xs
    · exact hsum xs hx
    · rw [hhg xs hx]; exact hg.1.2 xs hxs
  have he := hg.2 h hv (fun t => by by_cases ht : t = f <;> simp [h, ht, hgf])
  simpa [h] using (congrFun he f).symm

private theorem valid_midpoint {f : ℝ} {u v : ℝ → ℝ} (hu : Valid f u) (hv : Valid f v) :
    Valid f (fun x => (u x + v x) / 2) := by
  refine ⟨fun x => by linarith [hu.1 x, hv.1 x], ?_⟩
  have hs (xs : List ℝ) :
      (xs.map (fun x => (u x + v x) / 2)).sum = ((xs.map u).sum + (xs.map v).sum) / 2 := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  intro xs hx
  rw [hs]
  linarith [hu.2 xs hx, hv.2 xs hx]

private theorem minimal_midpoint_left {f : ℝ} {g u v : ℝ → ℝ} (hg : Minimal f g)
    (hu : Valid f u) (hv : Valid f v) (hmid : ∀ x, g x = (u x + v x) / 2) :
    Minimal f u := by
  refine ⟨hu, fun w hw hwu => ?_⟩
  have he := hg.2 _ (valid_midpoint hw hv) (fun x => by linarith [hmid x, hwu x])
  funext x
  have hx := congrFun he x
  change (w x + v x) / 2 = g x at hx
  linarith [hmid x]

private theorem lip_of_two_slopes {g : ℝ → ℝ} {a b : ℝ} (hg : LocallyAC g)
    (hs : ∀ᵐ x, deriv g x = a ∨ deriv g x = b) :
    LipschitzWith (max (Real.nnabs a) (Real.nnabs b)) g := by
  refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
  have hb : ∀ᵐ t, t ∈ uIoc y x → ‖deriv g t‖ ≤ (↑(max (Real.nnabs a) (Real.nnabs b)) : ℝ) := by
    filter_upwards [hs] with t ht _
    rcases ht with ht | ht
    · simpa only [ht, Real.norm_eq_abs, ← Real.coe_nnabs] using
        (show (↑(Real.nnabs a) : ℝ) ≤ ↑(max (Real.nnabs a) (Real.nnabs b)) from
          NNReal.coe_le_coe.mpr (le_max_left _ _))
    · simpa only [ht, Real.norm_eq_abs, ← Real.coe_nnabs] using
        (show (↑(Real.nnabs b) : ℝ) ≤ ↑(max (Real.nnabs a) (Real.nnabs b)) from
          NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  rw [(hg y x).integral_deriv_eq_sub] at hi
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hi

private theorem lip_of_dominated {u g : ℝ → ℝ} {K : ℝ≥0}
    (hg0 : g 0 = 0) (hg : LipschitzWith K g) (hu : Subadditive u)
    (hu2 : ∀ x, u x ≤ 2 * g x) :
    LipschitzWith (2 * K) u := by
  have hb (x : ℝ) : u x ≤ (↑(2 * K) : ℝ) * |x| := by
    have h := hg.dist_le_mul x 0
    simp only [Real.dist_eq, hg0, sub_zero] at h
    push_cast
    nlinarith [le_abs_self (g x), hu2 x]
  refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  constructor
  · have h := hu x (y - x)
    rw [show x + (y - x) = y by ring] at h
    have hr := hb (y - x)
    rw [abs_sub_comm y x] at hr
    linarith
  · have h := hu y (x - y)
    rw [show y + (x - y) = x by ring] at h
    linarith [hb (x - y)]

private def rightSlope (g : ℝ → ℝ) : ℝ :=
  sSup ((fun t => g t / t) '' Ioi 0)

private theorem slope_set_nonempty (g : ℝ → ℝ) :
    ((fun t => g t / t) '' Ioi 0).Nonempty := ⟨_, 1, by norm_num, rfl⟩

private def reflect (g : ℝ → ℝ) : ℝ → ℝ := fun t => g (-t)

private def leftSlope (g : ℝ → ℝ) : ℝ := -rightSlope (reflect g)

private theorem reflect_lip {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith K (reflect g) := by
  refine lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)
  simpa [reflect, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hg.dist_le_mul (-x) (-y)

private theorem reflect_subadd {g : ℝ → ℝ} (hg : Subadditive g) : Subadditive (reflect g) :=
  fun x y => by simpa [reflect, neg_add, add_comm] using hg (-x) (-y)

private theorem abs_quot_le {g : ℝ → ℝ} {K : ℝ≥0}
    (hg0 : g 0 = 0) (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) : |g t / t| ≤ K := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  simpa [Real.dist_eq, hg0, abs_of_pos ht] using hg.dist_le_mul t 0

private theorem quot_le_rightSlope {g : ℝ → ℝ} {K : ℝ≥0}
    (hg0 : g 0 = 0) (hg : LipschitzWith K g) {t : ℝ} (ht : 0 < t) :
    g t / t ≤ rightSlope g := by
  have hm : g t / t ∈ (fun s => g s / s) '' Ioi 0 := ⟨t, ht, rfl⟩
  refine le_csSup ?_ hm
  refine ⟨(K : ℝ), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (le_abs_self _).trans (abs_quot_le hg0 hg hs)

private theorem le_nat_mul {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg : Subadditive g)
    (t : ℝ) (n : ℕ) : g ((n : ℝ) * t) ≤ (n : ℝ) * g t := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (hg ((n : ℝ) * t) t).trans (add_le_add ih le_rfl)

private theorem quotient_compare {g : ℝ → ℝ} {K : ℝ≥0} (hg0 : g 0 = 0)
    (hg : LipschitzWith K g) (hsub : Subadditive g) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : g t / t ≤ g s / s + 2 * (K : ℝ) * s / t := by
  let n : ℕ := ⌊t / s⌋₊
  let r : ℝ := t - (n : ℝ) * s
  have h₁ : (n : ℝ) ≤ t / s := Nat.floor_le (div_nonneg ht.le hs.le)
  have h₂ : t / s < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : 0 ≤ r := by dsimp [r]; linarith [(le_div_iff₀ hs).mp h₁]
  have hrs : r < s := by
    dsimp [r]
    linarith [(div_lt_iff₀ hs).mp h₂]
  have hgr : g r ≤ (K : ℝ) * r := by
    have h := hg.dist_le_mul r 0
    simp only [Real.dist_eq, hg0, sub_zero, abs_of_nonneg hr] at h
    exact (le_abs_self _).trans h
  have hq := (abs_le.mp (abs_quot_le hg0 hg hs)).1
  have htEq : (n : ℝ) * s + r = t := by dsimp [r]; ring
  have hgT := (hsub ((n : ℝ) * s) r).trans (add_le_add (le_nat_mul hg0 hsub s n) hgr)
  rw [htEq] at hgT
  have hmul : (n : ℝ) * g s = (t - r) * (g s / s) := by
    rw [show t - r = (n : ℝ) * s by dsimp [r]; ring]
    field_simp
  rw [hmul] at hgT
  apply (div_le_iff₀ ht).mpr
  have hqr := mul_le_mul_of_nonneg_right hq hr
  have hKr := mul_le_mul_of_nonneg_left hrs.le (show 0 ≤ (K : ℝ) from K.2)
  have hEq : (g s / s + 2 * (K : ℝ) * s / t) * t =
      t * (g s / s) + 2 * (K : ℝ) * s := by field_simp
  rw [hEq]
  nlinarith

private theorem tendsto_rightSlope {g : ℝ → ℝ} {K : ℝ≥0} (hg0 : g 0 = 0)
    (hg : LipschitzWith K g) (hsub : Subadditive g) :
    Tendsto (fun t => g t / t) (𝓝[Ioi 0] 0) (𝓝 (rightSlope g)) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)
  obtain ⟨q, ⟨t, ht, rfl⟩, hq⟩ := exists_lt_of_lt_csSup (slope_set_nonempty g)
    (show rightSlope g - ε / 2 < rightSlope g by linarith)
  change 0 < t at ht
  let δ := (ε / 2) * t / (2 * (K : ℝ) + 1)
  have hden : 0 < 2 * (K : ℝ) + 1 := by positivity
  refine ⟨δ, by dsimp [δ]; positivity, fun s hs hd => ?_⟩
  change 0 < s at hs
  have hsδ : s < δ := by simpa [Real.dist_eq, abs_of_pos hs] using hd
  have hm := (lt_div_iff₀ hden).mp hsδ
  have herr : 2 * (K : ℝ) * s / t < ε / 2 := by
    apply (div_lt_iff₀ ht).mpr
    nlinarith
  have hle := quot_le_rightSlope hg0 hg hs
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith [quotient_compare hg0 hg hsub hs ht]

private theorem rightSlope_midpoint {g u v : ℝ → ℝ} {K K₁ K₂ : ℝ≥0}
    (hg0 : g 0 = 0) (hg : LipschitzWith K g) (hgsub : Subadditive g)
    (hu0 : u 0 = 0) (hu : LipschitzWith K₁ u) (husub : Subadditive u)
    (hv0 : v 0 = 0) (hv : LipschitzWith K₂ v) (hvsub : Subadditive v)
    (hmid : ∀ x, g x = (u x + v x) / 2) :
    rightSlope g = (rightSlope u + rightSlope v) / 2 := by
  letI : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h := ((tendsto_rightSlope hu0 hu husub).add
    (tendsto_rightSlope hv0 hv hvsub)).div_const (2 : ℝ)
  apply tendsto_nhds_unique (tendsto_rightSlope hg0 hg hgsub)
  convert h using 1
  funext t
  rw [hmid]
  ring

private theorem deriv_bounds {g : ℝ → ℝ} {K : ℝ≥0}
    (hg0 : g 0 = 0) (hg : LipschitzWith K g) (hsub : Subadditive g)
    {x : ℝ} (hx : DifferentiableAt ℝ g x) :
    leftSlope g ≤ deriv g x ∧ deriv g x ≤ rightSlope g := by
  have hr0 : reflect g 0 = 0 := by simpa [reflect] using hg0
  have upper (u v : ℝ) (h : u < v) : g v - g u ≤ rightSlope g * (v - u) := by
    have h₁ := hsub u (v - u)
    rw [show u + (v - u) = v by ring] at h₁
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp (quot_le_rightSlope hg0 hg (sub_pos.mpr h))]
  have lower (u v : ℝ) (h : u < v) : leftSlope g * (v - u) ≤ g v - g u := by
    have h₁ := hsub v (u - v)
    rw [show v + (u - v) = u by ring] at h₁
    have h₂ := (div_le_iff₀ (sub_pos.mpr h)).mp
      (quot_le_rightSlope hr0 (reflect_lip hg) (sub_pos.mpr h))
    simp only [reflect, neg_sub] at h₂
    unfold leftSlope
    linarith
  have h₁ : Monotone (fun t => g t - leftSlope g * t) := fun u v h => by
    rcases h.lt_or_eq with h | rfl
    · linarith [lower u v h]
    · rfl
  have h₂ : Monotone (fun t => rightSlope g * t - g t) := fun u v h => by
    rcases h.lt_or_eq with h | rfl
    · linarith [upper u v h]
    · rfl
  have hl := hx.hasDerivAt.sub ((hasDerivAt_id x).const_mul (leftSlope g))
  have hr := ((hasDerivAt_id x).const_mul (rightSlope g)).sub hx.hasDerivAt
  have hl' := h₁.deriv_nonneg (x := x)
  have hr' := h₂.deriv_nonneg (x := x)
  change HasDerivAt (fun t => g t - leftSlope g * t) _ x at hl
  change HasDerivAt (fun t => rightSlope g * t - g t) _ x at hr
  rw [hl.deriv, mul_one] at hl'
  rw [hr.deriv, mul_one] at hr'
  exact ⟨sub_nonneg.mp hl', sub_nonneg.mp hr'⟩

private theorem affine_of_ae_deriv {u g : ℝ → ℝ} {k d : ℝ}
    (hu : LocallyAC u) (hg : LocallyAC g)
    (h : ∀ᵐ x, deriv u x = k * deriv g x + d) (t : ℝ) :
    u t - u 0 = k * (g t - g 0) + d * t := by
  have he : (∫ x in (0 : ℝ)..t, deriv u x) =
      ∫ x in (0 : ℝ)..t, k * deriv g x + d :=
    intervalIntegral.integral_congr_ae (h.mono (fun _ hx _ => hx))
  rw [(hu 0 t).integral_deriv_eq_sub,
    intervalIntegral.integral_add ((hg 0 t).intervalIntegrable_deriv.const_mul k)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    (hg 0 t).integral_deriv_eq_sub, intervalIntegral.integral_const] at he
  simpa [mul_comm t d] using he

private theorem not_ae_const_deriv {g : ℝ → ℝ} {f : ℝ} (hg : LocallyAC g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hgf : g f = 1) (d : ℝ) :
    ¬ (∀ᵐ x, deriv g x = d) := by
  intro h
  have h' : ∀ᵐ x, deriv g x = 0 * deriv g x + d := by simpa using h
  have h1 := affine_of_ae_deriv hg hg h' 1
  have hf := affine_of_ae_deriv hg hg h' f
  simp [hg0, hg1] at h1
  simp [h1.symm, hg0, hgf] at hf

private theorem slopes_eq {g : ℝ → ℝ} {K : ℝ≥0} {f a b : ℝ} (hab : a < b)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hgf : g f = 1) (hg : LocallyAC g)
    (hl : LipschitzWith K g) (hsub : Subadditive g)
    (hs : ∀ᵐ x, deriv g x = a ∨ deriv g x = b) :
    leftSlope g = a ∧ rightSlope g = b := by
  have hAle : a ≤ leftSlope g := by
    have hr : rightSlope (reflect g) ≤ -a := by
      apply csSup_le (slope_set_nonempty (reflect g))
      rintro _ ⟨t, ht, rfl⟩
      change 0 < t at ht
      apply (div_le_iff₀ ht).mpr
      have h : (fun _ : ℝ => a) ≤ᵐ[volume] deriv g := hs.mono (fun x hx => by
        rcases hx with hx | hx <;> simp [hx, hab.le])
      have hi := intervalIntegral.integral_mono_ae (neg_nonpos.mpr ht.le)
        intervalIntegrable_const (hg (-t) 0).intervalIntegrable_deriv h
      rw [intervalIntegral.integral_const, (hg (-t) 0).integral_deriv_eq_sub, hg0] at hi
      simp only [smul_eq_mul, zero_sub, neg_neg] at hi
      dsimp [reflect]
      linarith
    unfold leftSlope
    linarith
  have hBle : rightSlope g ≤ b := by
    apply csSup_le (slope_set_nonempty g)
    rintro _ ⟨t, ht, rfl⟩
    change 0 < t at ht
    apply (div_le_iff₀ ht).mpr
    have h : deriv g ≤ᵐ[volume] (fun _ : ℝ => b) := hs.mono (fun x hx => by
      rcases hx with hx | hx <;> simp [hx, hab.le])
    have hi := intervalIntegral.integral_mono_ae ht.le (hg 0 t).intervalIntegrable_deriv
      intervalIntegrable_const h
    rw [(hg 0 t).integral_deriv_eq_sub, intervalIntegral.integral_const, hg0] at hi
    simpa [mul_comm] using hi
  have hd := hl.ae_differentiableAt_real
  constructor
  · apply le_antisymm _ hAle
    by_contra! ha
    apply not_ae_const_deriv hg hg0 hg1 hgf b
    filter_upwards [hd, hs] with x hx hh
    rcases hh with h | h
    · have := (deriv_bounds hg0 hl hsub hx).1
      linarith
    · exact h
  · apply le_antisymm hBle
    by_contra! hb
    apply not_ae_const_deriv hg hg0 hg1 hgf a
    filter_upwards [hd, hs] with x hx hh
    rcases hh with h | h
    · exact h
    · have := (deriv_bounds hg0 hl hsub hx).2
      linarith

private theorem left_eq_of_minimal_midpoint {f a b : ℝ} {g u v : ℝ → ℝ}
    (hg : Minimal f g) (hu : Valid f u) (hv : Valid f v)
    (hmid : ∀ x, g x = (u x + v x) / 2) (hgAC : LocallyAC g) (hab : a < b)
    (hs : ∀ᵐ x, deriv g x = a ∨ deriv g x = b) : u = g := by
  have huM := minimal_midpoint_left hg hu hv hmid
  have hvM := minimal_midpoint_left hg hv hu (fun x => by rw [hmid, add_comm])
  have hg0 : g 0 = 0 := by simpa using hg.int_eq_zero 0
  have hu0 : u 0 = 0 := by simpa using huM.int_eq_zero 0
  have hv0 : v 0 = 0 := by simpa using hvM.int_eq_zero 0
  have hg1 : g 1 = 0 := by simpa using hg.int_eq_zero 1
  have hu1 : u 1 = 0 := by simpa using huM.int_eq_zero 1
  have hgl := lip_of_two_slopes hgAC hs
  have hul := lip_of_dominated hg0 hgl huM.subadditive (fun x => by linarith [hmid x, hv.1 x])
  have hvl := lip_of_dominated hg0 hgl hvM.subadditive (fun x => by linarith [hmid x, hu.1 x])
  have huAC : LocallyAC u := fun _ _ => hul.lipschitzOnWith.absolutelyContinuousOnInterval
  have ⟨hglo, hghi⟩ := slopes_eq hab hg0 hg1 hg.target_eq_one hgAC hgl hg.subadditive hs
  have hhigh : rightSlope u + rightSlope v = 2 * b := by
    linarith [rightSlope_midpoint hg0 hgl hg.subadditive
      hu0 hul huM.subadditive hv0 hvl hvM.subadditive hmid]
  have hlow : leftSlope u + leftSlope v = 2 * a := by
    have hh := rightSlope_midpoint (g := reflect g) (u := reflect u) (v := reflect v)
      (by simpa [reflect] using hg0) (reflect_lip hgl) (reflect_subadd hg.subadditive)
      (by simpa [reflect] using hu0) (reflect_lip hul) (reflect_subadd huM.subadditive)
      (by simpa [reflect] using hv0) (reflect_lip hvl) (reflect_subadd hvM.subadditive)
      (fun x => hmid (-x))
    unfold leftSlope at hglo ⊢
    linarith
  let k := (rightSlope u - leftSlope u) / (b - a)
  let d := leftSlope u - k * a
  have hka : k * a + d = leftSlope u := by dsimp [d]; ring
  have hkb : k * b + d = rightSlope u := by
    dsimp [d, k]
    have : b - a ≠ 0 := by linarith
    field_simp
    ring
  have haff : ∀ᵐ x, deriv u x = k * deriv g x + d := by
    filter_upwards [hul.ae_differentiableAt_real, hvl.ae_differentiableAt_real, hs] with x hx hy h
    have he : deriv g x = (deriv u x + deriv v x) / 2 := by
      have hf : g = fun t => (u t + v t) / 2 := funext hmid
      rw [hf]
      exact ((hx.hasDerivAt.add hy.hasDerivAt).div_const 2).deriv
    have ⟨huLo, huHi⟩ := deriv_bounds hu0 hul huM.subadditive hx
    have ⟨hvLo, hvHi⟩ := deriv_bounds hv0 hvl hvM.subadditive hy
    rcases h with h | h
    · rw [h, hka]
      linarith
    · rw [h, hkb]
      linarith
  have hval (t : ℝ) : u t = k * g t + d * t := by
    simpa [hu0, hg0] using affine_of_ae_deriv huAC hgAC haff t
  have hd : d = 0 := by simpa [hu1, hg1] using (hval 1).symm
  have hk : k = 1 := by
    simpa [huM.target_eq_one, hg.target_eq_one, hd] using (hval f).symm
  funext t
  simpa [hk, hd] using hval t

/-- Basu–Hildebrand–Köppe, Conjecture 2.18, for the one-row infinite group. -/
theorem generalized_two_slope {f : ℝ} {g : ℝ → ℝ} (hg : Minimal f g)
    (hAC : LocallyAC g) (hslopes : ∃ a b : ℝ, ∀ᵐ x, deriv g x = a ∨ deriv g x = b) :
    Extreme f g := by
  obtain ⟨a, b, hs⟩ := hslopes
  have hg0 : g 0 = 0 := by simpa using hg.int_eq_zero 0
  have hg1 : g 1 = 0 := by simpa using hg.int_eq_zero 1
  rcases lt_trichotomy a b with hab | hab | hba
  · refine ⟨hg.1, fun u v hu hv hmid => ?_⟩
    exact ⟨left_eq_of_minimal_midpoint hg hu hv hmid hAC hab hs,
      left_eq_of_minimal_midpoint hg hv hu (fun x => by rw [hmid, add_comm]) hAC hab hs⟩
  · exact (not_ae_const_deriv hAC hg0 hg1 hg.target_eq_one b
      (hs.mono (fun _ h => by simpa [hab] using h))).elim
  · have hs' : ∀ᵐ x, deriv g x = b ∨ deriv g x = a := hs.mono (fun _ h => h.symm)
    refine ⟨hg.1, fun u v hu hv hmid => ?_⟩
    exact ⟨left_eq_of_minimal_midpoint hg hu hv hmid hAC hba hs',
      left_eq_of_minimal_midpoint hg hv hu (fun x => by rw [hmid, add_comm]) hAC hba hs'⟩

#print axioms generalized_two_slope

end

end InfiniteGroup
