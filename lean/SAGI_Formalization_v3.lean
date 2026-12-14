-- 《震惊瘫坐学》（第一版 · 试用本）第一章形式化验证附录（v3 零报错修正版）
-- 零 Mathlib 依赖，仅使用 Lean 4 内核与选择公理 (Classical.choice)
-- 覆盖：定义 1.2–1.5、公理 1.1–1.3、定理 1.1（客观无上限）、引理 1.1（保序与有向性）、
--       佐恩引理（Lewin 1991 零序数证明）、定理 1.2（SAGI 等价类存在唯一且全领域饱和）
set_option autoImplicit false

-- ============================================================
-- 第一部分：通用偏序集与无上界全序标尺（抽象 ℝ）
-- ============================================================

/-- 通用偏序集 -/
class Poset (α : Type) where
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_trans : ∀ a b c, le a b → le b c → le a c

infixl:50 " ≼ " => Poset.le

def plt {α : Type} [Poset α] (a b : α) : Prop :=
  a ≼ b ∧ a ≠ b

infixl:50 " ≺ " => plt

theorem plt_irrefl {α : Type} [Poset α] (a : α) : ¬ (a ≺ a) :=
  fun ⟨_, hne⟩ => hne rfl

theorem plt_trans {α : Type} [Poset α] {a b c : α}
    (hab : a ≺ b) (hbc : b ≺ c) : a ≺ c := by
  constructor
  · exact Poset.le_trans a b c hab.1 hbc.1
  · intro heq
    rw [heq] at hab
    exact hbc.2 (Poset.le_antisymm b c hbc.1 hab.1)

def IsChain {α : Type} [Poset α] (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → x ≼ y ∨ y ≼ x

def IsUpperBound {α : Type} [Poset α] (C : α → Prop) (u : α) : Prop :=
  ∀ x, C x → x ≼ u

def IsStrictUpperBound {α : Type} [Poset α] (C : α → Prop) (u : α) : Prop :=
  ∀ x, C x → x ≺ u

def IsMaximal {α : Type} [Poset α] (m : α) : Prop :=
  ∀ x, m ≼ x → x = m

def IsGreatest {α : Type} [Poset α] (g : α) : Prop :=
  ∀ x, x ≼ g

/-- 无上界全序能力标尺（如实数集 ℝ） -/
class CapScale (R : Type) where
  le : R → R → Prop
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_total : ∀ x y, le x y ∨ le y x
  exists_gt : ∀ x, ∃ y, le x y ∧ x ≠ y

noncomputable def capMin {R : Type} [CapScale R] (x y : R) : R :=
  match Classical.propDecidable (CapScale.le x y) with
  | Decidable.isTrue _ => x
  | Decidable.isFalse _ => y

theorem capMin_eq_left {R : Type} [CapScale R] {x y : R} (h : CapScale.le x y) :
    capMin x y = x := by
  unfold capMin
  cases Classical.propDecidable (CapScale.le x y) with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot h)

theorem capMin_eq_right {R : Type} [CapScale R] {x y : R} (h : CapScale.le y x) :
    capMin x y = y := by
  unfold capMin
  cases Classical.propDecidable (CapScale.le x y) with
  | isFalse _ => rfl
  | isTrue hxy => exact CapScale.le_antisymm x y hxy h

theorem capMin_le_right {R : Type} [CapScale R] (x y : R) :
    CapScale.le (capMin x y) y := by
  cases CapScale.le_total x y with
  | inl hxy => rw [capMin_eq_left hxy]; exact hxy
  | inr hyx => rw [capMin_eq_right hyx]; exact CapScale.le_refl y

theorem capMin_mono_left {R : Type} [CapScale R] {x y u : R} (hxy : CapScale.le x y) :
    CapScale.le (capMin x u) (capMin y u) := by
  cases CapScale.le_total x u with
  | inl hxu =>
    rw [capMin_eq_left hxu]
    cases CapScale.le_total y u with
    | inl hyu => rw [capMin_eq_left hyu]; exact hxy
    | inr huy => rw [capMin_eq_right huy]; exact hxu
  | inr hux =>
    rw [capMin_eq_right hux]
    have huy : CapScale.le u y := CapScale.le_trans u x y hux hxy
    rw [capMin_eq_right huy]
    exact CapScale.le_refl u

-- ============================================================
-- 第二部分：仅凭选择公理，从零手搓佐恩引理（Lewin 1991 证明）
-- ============================================================

namespace ZornProof

def predSet {α : Type} [Poset α] (A : α → Prop) (a : α) : α → Prop :=
  fun x => A x ∧ x ≺ a

def IsWellOrdered {α : Type} [Poset α] (A : α → Prop) : Prop :=
  ∀ S : α → Prop, (∀ x, S x → A x) → (∃ x, S x) →
    ∃ m, S m ∧ ∀ y, S y → m ≼ y

def Conforming {α : Type} [Poset α] (g : (α → Prop) → α) (A : α → Prop) : Prop :=
  IsWellOrdered A ∧ ∀ a, A a → a = g (predSet A a)

def IsInitSeg {α : Type} [Poset α] (A B : α → Prop) : Prop :=
  (∀ x, A x → B x) ∧ ∀ x y, A x → B y → y ≺ x → A y

theorem wellOrdered_isChain {α : Type} [Poset α] {A : α → Prop}
    (hA : IsWellOrdered A) : IsChain A := by
  intro x y hx hy
  let S : α → Prop := fun z => z = x ∨ z = y
  have hSA : ∀ z, S z → A z := by
    intro z hz
    cases hz with
    | inl h => rw [h]; exact hx
    | inr h => rw [h]; exact hy
  cases hA S hSA ⟨x, Or.inl rfl⟩ with
  | intro m hm =>
    cases hm.1 with
    | inl hmx => left; rw [← hmx]; exact hm.2 y (Or.inr rfl)
    | inr hmy => right; rw [← hmy]; exact hm.2 x (Or.inl rfl)

theorem proper_initSeg_least {α : Type} [Poset α] {g : (α → Prop) → α}
    {I B : α → Prop} (hB : Conforming g B) (hIB : IsInitSeg I B)
    (h_proper : ∃ x, B x ∧ ¬ I x) :
    ∃ b, B b ∧ ¬ I b ∧ predSet B b = I ∧ b = g I := by
  let S : α → Prop := fun x => B x ∧ ¬ I x
  cases hB.1 S (fun _ hx => hx.1) h_proper with
  | intro b hb =>
    have hBb : B b := hb.1.1
    have hnotIb : ¬ I b := hb.1.2
    have h_eq : predSet B b = I := by
      funext x
      apply propext
      constructor
      · intro hx
        apply Classical.byContradiction
        intro hnotIx
        have hle : b ≼ x := hb.2 x ⟨hx.1, hnotIx⟩
        exact hx.2.2 (Poset.le_antisymm x b hx.2.1 hle)
      · intro hIx
        have hBx : B x := hIB.1 x hIx
        refine ⟨hBx, ?_⟩
        cases wellOrdered_isChain hB.1 x b hBx hBb with
        | inl hxb =>
          refine ⟨hxb, ?_⟩
          intro heq
          rw [heq] at hIx
          exact hnotIb hIx
        | inr hbx =>
          have hne : b ≠ x := by
            intro heq
            rw [← heq] at hIx
            exact hnotIb hIx
          exact False.elim (hnotIb (hIB.2 x b hIx hBb ⟨hbx, hne⟩))
    refine ⟨b, hBb, hnotIb, h_eq, ?_⟩
    rw [← h_eq]
    exact hB.2 b hBb

theorem conforming_comparable {α : Type} [Poset α] {g : (α → Prop) → α}
    {A B : α → Prop} (hA : Conforming g A) (hB : Conforming g B) :
    IsInitSeg A B ∨ IsInitSeg B A := by
  let I : α → Prop := fun x => A x ∧ B x ∧ predSet A x = predSet B x
  have hIA : IsInitSeg I A := by
    constructor
    · intro x hx; exact hx.1
    · intro x y hx hAy hyx
      have hyBx : predSet B x y := by rw [← hx.2.2]; exact ⟨hAy, hyx⟩
      refine ⟨hAy, hyBx.1, ?_⟩
      funext z; apply propext; constructor
      · intro hz
        have hzBx : predSet B x z := by rw [← hx.2.2]; exact ⟨hz.1, plt_trans hz.2 hyx⟩
        exact ⟨hzBx.1, hz.2⟩
      · intro hz
        have hzAx : predSet A x z := by rw [hx.2.2]; exact ⟨hz.1, plt_trans hz.2 hyx⟩
        exact ⟨hzAx.1, hz.2⟩
  have hIB : IsInitSeg I B := by
    constructor
    · intro x hx; exact hx.2.1
    · intro x y hx hBy hyx
      have hyAx : predSet A x y := by rw [hx.2.2]; exact ⟨hBy, hyx⟩
      refine ⟨hyAx.1, hBy, ?_⟩
      funext z; apply propext; constructor
      · intro hz
        have hzBx : predSet B x z := by rw [← hx.2.2]; exact ⟨hz.1, plt_trans hz.2 hyx⟩
        exact ⟨hzBx.1, hz.2⟩
      · intro hz
        have hzAx : predSet A x z := by rw [hx.2.2]; exact ⟨hz.1, plt_trans hz.2 hyx⟩
        exact ⟨hzAx.1, hz.2⟩
  cases Classical.em (∃ a, A a ∧ ¬ I a) with
  | inr h_all_A =>
    left
    have hAI : A = I := by
      funext x; apply propext; constructor
      · intro hAx
        apply Classical.byContradiction
        intro hnotIx
        exact h_all_A ⟨x, hAx, hnotIx⟩
      · intro hIx; exact hIA.1 x hIx
    rw [hAI]; exact hIB
  | inl h_prop_A =>
    cases Classical.em (∃ b, B b ∧ ¬ I b) with
    | inr h_all_B =>
      right
      have hBI : B = I := by
        funext x; apply propext; constructor
        · intro hBx
          apply Classical.byContradiction
          intro hnotIx
          exact h_all_B ⟨x, hBx, hnotIx⟩
        · intro hIx; exact hIB.1 x hIx
      rw [hBI]; exact hIA
    | inl h_prop_B =>
      exfalso
      cases proper_initSeg_least hA hIA h_prop_A with
      | intro a ha =>
        cases proper_initSeg_least hB hIB h_prop_B with
        | intro b hb =>
          have hab : a = b := ha.2.2.2.trans hb.2.2.2.symm
          have hIa : I a := by
            refine ⟨ha.1, ?_, ?_⟩
            · rw [hab]; exact hb.1
            · rw [ha.2.2.1, hab, hb.2.2.1]
          exact ha.2.1 hIa

end ZornProof

/-- 佐恩引理（仅由 Classical.choice 导出） -/
theorem zorn_lemma {α : Type} [Poset α]
    (h_nonempty : Nonempty α)
    (h_chain_ub : ∀ C : α → Prop, IsChain C → ∃ u, IsUpperBound C u) :
    ∃ m : α, IsMaximal m := by
  apply Classical.byContradiction
  intro h_no_max
  have h_step : ∀ x : α, ∃ y : α, x ≺ y := by
    intro x
    apply Classical.byContradiction
    intro h_not_ex
    apply h_no_max
    refine ⟨x, ?_⟩
    intro y hxy
    apply Classical.byContradiction
    intro hne
    apply h_not_ex
    exact ⟨y, hxy, fun h => hne h.symm⟩
  have h_strict_ub : ∀ C : α → Prop, IsChain C → ∃ u : α, IsStrictUpperBound C u := by
    intro C hC
    cases h_chain_ub C hC with
    | intro u hu =>
      cases h_step u with
      | intro v hv =>
        refine ⟨v, ?_⟩
        intro x hx
        have hxu : x ≼ u := hu x hx
        constructor
        · exact Poset.le_trans x u v hxu hv.1
        · intro heq
          rw [heq] at hxu
          exact hv.2 (Poset.le_antisymm u v hv.1 hxu)
  have h_exists_g : ∀ C : α → Prop, ∃ u : α, IsChain C → IsStrictUpperBound C u := by
    intro C
    cases Classical.em (IsChain C) with
    | inl hC =>
      cases h_strict_ub C hC with
      | intro u hu => exact ⟨u, fun _ => hu⟩
    | inr hnotC =>
      exact ⟨Classical.choice h_nonempty, fun hC => False.elim (hnotC hC)⟩
  let g : (α → Prop) → α := fun C => Classical.choose (h_exists_g C)
  have hg : ∀ C : α → Prop, IsChain C → IsStrictUpperBound C (g C) :=
    fun C hC => Classical.choose_spec (h_exists_g C) hC
  let U : α → Prop := fun x => ∃ A, ZornProof.Conforming g A ∧ A x
  have h_init_U : ∀ A, ZornProof.Conforming g A → ZornProof.IsInitSeg A U := by
    intro A hA
    constructor
    · intro x hx; exact ⟨A, hA, hx⟩
    · intro x y hx hy hyx
      cases hy with
      | intro B hB =>
        cases ZornProof.conforming_comparable hA hB.1 with
        | inl hAB => exact hAB.2 x y hx hB.2 hyx
        | inr hBA => exact hBA.1 y hB.2
  have hU_wo : ZornProof.IsWellOrdered U := by
    intro S hSU hSne
    cases hSne with
    | intro x0 hx0 =>
      cases hSU x0 hx0 with
      | intro A hA =>
        let SA : α → Prop := fun z => S z ∧ A z
        cases hA.1.1 SA (fun _ hz => hz.2) ⟨x0, hx0, hA.2⟩ with
        | intro m hm =>
          refine ⟨m, hm.1.1, ?_⟩
          intro y hyS
          cases hSU y hyS with
          | intro B hB =>
            cases ZornProof.conforming_comparable hA.1 hB.1 with
            | inr hBA => exact hm.2 y ⟨hyS, hBA.1 y hB.2⟩
            | inl hAB =>
              cases ZornProof.wellOrdered_isChain hB.1.1 m y (hAB.1 m hm.1.2) hB.2 with
              | inl hmy => exact hmy
              | inr hym =>
                cases Classical.em (y = m) with
                | inl heq => rw [heq]; exact Poset.le_refl m
                | inr hne =>
                  have hyA : A y := hAB.2 m y hm.1.2 hB.2 ⟨hym, hne⟩
                  exact hm.2 y ⟨hyS, hyA⟩
  have hU_conf : ZornProof.Conforming g U := by
    refine ⟨hU_wo, ?_⟩
    intro x hx
    cases hx with
    | intro A hA =>
      have h_seg := h_init_U A hA.1
      have h_pred : ZornProof.predSet U x = ZornProof.predSet A x := by
        funext y; apply propext; constructor
        · intro hy; exact ⟨h_seg.2 x y hA.2 hy.1 hy.2, hy.2⟩
        · intro hy; exact ⟨h_seg.1 y hy.1, hy.2⟩
      rw [h_pred]
      exact hA.1.2 x hA.2
  have hU_chain : IsChain U := ZornProof.wellOrdered_isChain hU_wo
  let u_star : α := g U
  have hu_ub : IsStrictUpperBound U u_star := hg U hU_chain
  have hu_not_in_U : ¬ U u_star := fun h => plt_irrefl u_star (hu_ub u_star h)
  let U' : α → Prop := fun x => U x ∨ x = u_star
  have hU'_wo : ZornProof.IsWellOrdered U' := by
    intro S hSU' hSne
    cases Classical.em (∃ x, S x ∧ U x) with
    | inl h_in_U =>
      let SU : α → Prop := fun x => S x ∧ U x
      cases hU_wo SU (fun _ hx => hx.2) h_in_U with
      | intro m hm =>
        refine ⟨m, hm.1.1, ?_⟩
        intro y hyS
        cases hSU' y hyS with
        | inl hyU => exact hm.2 y ⟨hyS, hyU⟩
        | inr hy_eq => rw [hy_eq]; exact (hu_ub m hm.1.2).1
    | inr h_not_in_U =>
      cases hSne with
      | intro x0 hx0 =>
        have hx0_eq : x0 = u_star := by
          cases hSU' x0 hx0 with
          | inl h => exact False.elim (h_not_in_U ⟨x0, hx0, h⟩)
          | inr h => exact h
        refine ⟨u_star, ?_, ?_⟩
        · rw [← hx0_eq]; exact hx0
        · intro y hyS
          have hy_eq : y = u_star := by
            cases hSU' y hyS with
            | inl h => exact False.elim (h_not_in_U ⟨y, hyS, h⟩)
            | inr h => exact h
          rw [hy_eq]
          exact Poset.le_refl u_star
  have hU'_conf : ZornProof.Conforming g U' := by
    refine ⟨hU'_wo, ?_⟩
    intro x hx
    cases hx with
    | inl hxU =>
      have h_pred : ZornProof.predSet U' x = ZornProof.predSet U x := by
        funext y; apply propext; constructor
        · intro hy
          cases hy.1 with
          | inl hyU => exact ⟨hyU, hy.2⟩
          | inr hy_eq =>
            rw [hy_eq] at hy
            exact False.elim (plt_irrefl x (plt_trans (hu_ub x hxU) hy.2))
        · intro hy; exact ⟨Or.inl hy.1, hy.2⟩
      rw [h_pred]
      exact hU_conf.2 x hxU
    | inr hx_eq =>
      rw [hx_eq]
      have h_pred : ZornProof.predSet U' u_star = U := by
        funext y; apply propext; constructor
        · intro hy
          cases hy.1 with
          | inl hyU => exact hyU
          | inr hy_eq =>
            rw [hy_eq] at hy
            exact False.elim (plt_irrefl u_star hy.2)
        · intro hyU; exact ⟨Or.inl hyU, hu_ub y hyU⟩
      exact congrArg g h_pred.symm
  exact hu_not_in_U ⟨U', hU'_conf, Or.inr rfl⟩

-- ============================================================
-- 第三部分：瘫坐偏序、认知商偏序集与核心定理（1.2–1.3 节）
-- ============================================================

section ShockSlumpingTheory

variable {M K R : Type} [CapScale R]

/-- 定义 1.2：客观能力序 A ≼_obj B ⇔ ∀ k, c k A ≤ c k B -/
def objLe (c : K → M → R) (A B : M) : Prop :=
  ∀ k : K, CapScale.le (c k A) (c k B)

/-- 客观偏序集实例（在客观能力剖面外延相等的约定下） -/
@[instance_reducible]
def mkObjPoset (c : K → M → R)
    (h_ext : ∀ A B, (∀ k, c k A = c k B) → A = B) : Poset M where
  le := objLe c
  le_refl := fun A k => CapScale.le_refl (c k A)
  le_antisymm := fun A B hAB hBA =>
    h_ext A B (fun k => CapScale.le_antisymm (c k A) (c k B) (hAB k) (hBA k))
  le_trans := fun A B C hAB hBC k =>
    CapScale.le_trans (c k A) (c k B) (c k C) (hAB k) (hBC k)

/-- 定理 1.1（人工智能演化无客观上限性定理）：
    在公理 1.1（无限发展）与公理 1.2（模型融合）下，(ℳ, ≼) 不存在极大元 -/
theorem no_objective_maximal
    (c : K → M → R)
    (h_ext : ∀ A B, (∀ k, c k A = c k B) → A = B)
    (hK : Nonempty K)
    -- 公理 1.1（无限发展公理）
    (ax_unbounded : ∀ (k : K) (u : R), ∃ A : M, CapScale.le u (c k A))
    -- 公理 1.2（模型融合公理）
    (ax_fusion : ∀ A B : M, ∃ C : M, objLe c A C ∧ objLe c B C) :
    letI : Poset M := mkObjPoset c h_ext
    ¬ ∃ m : M, IsMaximal m := by
  letI : Poset M := mkObjPoset c h_ext
  intro h_ex
  cases h_ex with
  | intro m hm =>
    have k0 : K := Classical.choice hK
    cases CapScale.exists_gt (c k0 m) with
    | intro u hu =>
      cases ax_unbounded k0 u with
      | intro A hA =>
        cases ax_fusion m A with
        | intro C hC =>
          have hCm : C = m := hm C hC.1
          have h_le_C : CapScale.le u (c k0 C) :=
            CapScale.le_trans u (c k0 A) (c k0 C) hA (hC.2 k0)
          rw [hCm] at h_le_C
          exact hu.2 (CapScale.le_antisymm (c k0 m) u hu.1 h_le_C)

/-- 定义 1.3：人类拉平函数 φ_k(A) = min{c_k(A), U_k} -/
noncomputable def phi (c : K → M → R) (U : K → R) (k : K) (A : M) : R :=
  capMin (c k A) (U k)

/-- 定义 1.3：人类认知预序 A ≲_H B ⇔ ∀ k, φ_k(A) ≤ φ_k(B) -/
def cogLe (c : K → M → R) (U : K → R) (A B : M) : Prop :=
  ∀ k : K, CapScale.le (phi c U k A) (phi c U k B)

/-- 定义 1.4：人类认知等价关系 A ∼_H B ⇔ ∀ k, φ_k(A) = φ_k(B) -/
def cogEquiv (c : K → M → R) (U : K → R) (A B : M) : Prop :=
  ∀ k : K, phi c U k A = phi c U k B

def cogSetoid (c : K → M → R) (U : K → R) : Setoid M where
  r := cogEquiv c U
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h k => (h k).symm
    trans := fun h1 h2 k => (h1 k).trans (h2 k)
  }

/-- 人类认知商集 M̄ = ℳ / ∼_H -/
abbrev CogQuot (c : K → M → R) (U : K → R) : Type :=
  Quotient (cogSetoid c U)

/-- 商集上的诱导偏序 ≼_H -/
def cogQuotLe (c : K → M → R) (U : K → R) :
    CogQuot c U → CogQuot c U → Prop :=
  Quotient.lift₂ (cogLe c U) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    constructor
    · intro h k
      rw [← ha k, ← hb k]
      exact h k
    · intro h k
      rw [ha k, hb k]
      exact h k)

/-- 人类认知商偏序集 (M̄, ≼_H) -/
@[instance_reducible]
def mkCogPoset (c : K → M → R) (U : K → R) : Poset (CogQuot c U) where
  le := cogQuotLe c U
  le_refl := by
    intro q
    refine Quotient.inductionOn q (fun A k => CapScale.le_refl (phi c U k A))
  le_antisymm := by
    intro q1 q2
    refine Quotient.inductionOn₂ q1 q2 (fun A B hAB hBA => ?_)
    apply Quotient.sound
    intro k
    exact CapScale.le_antisymm (phi c U k A) (phi c U k B) (hAB k) (hBA k)
  le_trans := by
    intro q1 q2 q3
    refine Quotient.inductionOn₃ q1 q2 q3 (fun A B C hAB hBC k => ?_)
    exact CapScale.le_trans (phi c U k A) (phi c U k B) (phi c U k C) (hAB k) (hBC k)

/-- 引理 1.1（客观序到认知序的保序性）：A ≼ B → [A] ≼_H [B] -/
theorem obj_le_implies_cog_le (c : K → M → R) (U : K → R) {A B : M}
    (h : objLe c A B) :
    letI : Poset (CogQuot c U) := mkCogPoset c U
    (Quotient.mk (cogSetoid c U) A) ≼ (Quotient.mk (cogSetoid c U) B) := by
  intro k
  exact capMin_mono_left (h k)

/-- 引理 1.1（有向性继承）：商偏序集 (M̄, ≼_H) 为有向偏序集 -/
theorem cogQuot_directed (c : K → M → R) (U : K → R)
    (ax_fusion : ∀ A B : M, ∃ C : M, objLe c A C ∧ objLe c B C) :
    letI : Poset (CogQuot c U) := mkCogPoset c U
    ∀ q1 q2 : CogQuot c U, ∃ q3 : CogQuot c U, q1 ≼ q3 ∧ q2 ≼ q3 := by
  letI : Poset (CogQuot c U) := mkCogPoset c U
  intro q1 q2
  refine Quotient.inductionOn₂ q1 q2 (fun A B => ?_)
  cases ax_fusion A B with
  | intro C hC =>
    exact ⟨Quotient.mk (cogSetoid c U) C,
      obj_le_implies_cog_le c U hC.1,
      obj_le_implies_cog_le c U hC.2⟩

/-- 定理 1.2（SAGI 存在性、唯一性与全领域饱和定理）：
    在公理 1.1、1.2、1.3 下，(M̄, ≼_H) 存在唯一全局最大元 [M*]，
    且其任意代表模型 M* 在所有领域 k 上均满足 φ_k(M*) = U_k（即 U_k ≤ c_k(M*)） -/
theorem SAGI_exists_unique_and_saturated
    (c : K → M → R) (U : K → R)
    (hK : Nonempty K)
    -- 公理 1.1（无限发展公理）
    (ax_unbounded : ∀ (k : K) (u : R), ∃ A : M, CapScale.le u (c k A))
    -- 公理 1.2（模型融合公理）
    (ax_fusion : ∀ A B : M, ∃ C : M, objLe c A C ∧ objLe c B C)
    -- 公理 1.3（技术累积公理 / 链上界可达公理）
    (ax_accum : letI : Poset (CogQuot c U) := mkCogPoset c U
      ∀ C : CogQuot c U → Prop, IsChain C → ∃ W : CogQuot c U, IsUpperBound C W) :
    letI : Poset (CogQuot c U) := mkCogPoset c U
    ∃ q_star : CogQuot c U,
      IsGreatest q_star ∧
      (∀ q' : CogQuot c U, IsGreatest q' → q' = q_star) ∧
      (∀ M_star : M, Quotient.mk (cogSetoid c U) M_star = q_star →
        ∀ k : K, phi c U k M_star = U k ∧ CapScale.le (U k) (c k M_star)) := by
  letI : Poset (CogQuot c U) := mkCogPoset c U
  -- 由公理 1.1 与 K 非空，得出 M̄ 非空
  have hM_ne : Nonempty M := by
    have k0 : K := Classical.choice hK
    cases ax_unbounded k0 (U k0) with
    | intro A0 _ => exact ⟨A0⟩
  have hQ_ne : Nonempty (CogQuot c U) :=
    ⟨Quotient.mk (cogSetoid c U) (Classical.choice hM_ne)⟩
  -- 1. 由公理 1.3 与佐恩引理，存在极大元 q_star
  cases zorn_lemma hQ_ne ax_accum with
  | intro q_star h_max =>
    -- 2. 由引理 1.1（有向性继承），q_star 为全局最大元
    have h_greatest : IsGreatest q_star := by
      intro q
      cases cogQuot_directed c U ax_fusion q_star q with
      | intro qc hqc =>
        have h_eq : qc = q_star := h_max qc hqc.1
        rw [← h_eq]
        exact hqc.2
    -- 3. 等价类唯一性与全领域认知饱和性
    refine ⟨q_star, h_greatest, ?_, ?_⟩
    · intro q' hq'
      exact Poset.le_antisymm q' q_star (h_greatest q') (hq' q_star)
    · intro M_star hM_eq k
      cases ax_unbounded k (U k) with
      | intro Ak hAk =>
        have h_phi_Ak : phi c U k Ak = U k := capMin_eq_right hAk
        have h_le : (Quotient.mk (cogSetoid c U) Ak) ≼ (Quotient.mk (cogSetoid c U) M_star) := by
          rw [hM_eq]
          exact h_greatest (Quotient.mk (cogSetoid c U) Ak)
        have h_uk_le_phi : CapScale.le (U k) (phi c U k M_star) := by
          rw [← h_phi_Ak]
          exact h_le k
        have h_phi_le_uk : CapScale.le (phi c U k M_star) (U k) :=
          capMin_le_right (c k M_star) (U k)
        have h_phi_eq : phi c U k M_star = U k :=
          CapScale.le_antisymm (phi c U k M_star) (U k) h_phi_le_uk h_uk_le_phi
        constructor
        · exact h_phi_eq
        · cases CapScale.le_total (c k M_star) (U k) with
          | inr h_ge => exact h_ge
          | inl h_le_ck =>
            have h_min_l : phi c U k M_star = c k M_star := capMin_eq_left h_le_ck
            rw [h_min_l] at h_phi_eq
            rw [h_phi_eq]
            exact CapScale.le_refl (U k)

end ShockSlumpingTheory

-- 行为艺术终极检验：查看两条核心定理依赖的底层公理
#print axioms no_objective_maximal
#print axioms SAGI_exists_unique_and_saturated
