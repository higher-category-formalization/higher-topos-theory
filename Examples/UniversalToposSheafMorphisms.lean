module

import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Concrete positive and negative witnesses for `UniversalToposSheafMorphisms`

We instantiate `sheavesOnLTop` and `UniversalMorphismSystem.ofSheavesOnLTop` on the concrete
two-site poset `LTop = nerve SitePoset` (where `SitePoset ≃ Prop × Bool` with the product partial
order) with target `Shat = nerve Prop` and two étale slices indexed by `b : Bool`:

- **Sheaves vs. non-sheaves (HTT Notation 6.3.5.19)**:
  - `sheaf0 (P, _) := P`, `sheaf1 (P, b) := P ∨ (b = true)`, `sheaf2 (_, _) := True` are all sheaves
    (`IsToposPresheafSheaf`).
  - `nonSheaf (_, _) := False` fails to preserve the empty limit (`¬ IsToposPresheafSheaf`).
- **Universal vs. non-universal morphisms (HTT Definition 6.3.5.22 & Remark 6.3.5.23)**:
  - Identities are universal (`example_identity_universal`).
  - `edge02 : F₀ ⟶ F₂` and `edge01 : F₀ ⟶ F₁` are non-equivalence universal morphisms
    (`isUniversalMorphism_edge02`, `isUniversalMorphism_edge01`, `not_isEquivalenceEdge_edge01`).
  - `edge12 : F₁ ⟶ F₂` fails the pullback-square condition at `P = False`
    (`not_isUniversalMorphism_edge12`).
  - The square `F₀ ⟶ F₁` over `F₀ ⟶ F₂` along `edge12 : F₁ ⟶ F₂` is a pullback square in
    `sheavesOnLTop`, demonstrating `isUniversalMorphism_of_pullback` (`example_pullback_universal`).
  - A 2-simplex `F₀ ⟶ F₀ ⟶ F₁` demonstrates `isUniversalMorphism_comp`
    (`example_composition_universal`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.UniversalToposSheafMorphisms

noncomputable section

/-! ### Complete-lattice limits in `nerve Prop` and poset nerve helpers -/

/-- The product partial order `Prop × Bool`, wrapped as a dedicated structure to avoid the
`CategoryTheory.uniformProd` vs `Preorder.smallCategory` instance diamond. -/
private structure SitePoset where
  prop : Prop
  flag : Bool

private instance : PartialOrder SitePoset where
  le x y := (x.prop → y.prop) ∧ (x.flag ≤ y.flag)
  le_refl _ := ⟨id, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun hp ↦ h₂.1 (h₁.1 hp), h₁.2.trans h₂.2⟩
  le_antisymm x y h₁ h₂ := by
    cases x; cases y
    congr 1
    · exact propext ⟨h₁.1, h₂.1⟩
    · exact le_antisymm h₁.2 h₂.2

/-- A monotone binary map between partial orders induces a simplicial map from the product of their
nerves. -/
private def nerveProdMap {P Q R : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (f : P → Q → R) (hf : ∀ ⦃p₁ p₂ : P⦄ ⦃q₁ q₂ : Q⦄, p₁ ≤ p₂ → q₁ ≤ q₂ → f p₁ q₁ ≤ f p₂ q₂) :
    nerve P ⊗ nerve Q ⟶ nerve R where
  app _ := TypeCat.ofHom fun ⟨x, y⟩ ↦
    { obj := fun k ↦ f (x.obj k) (y.obj k)
      map := fun h ↦ homOfLE (hf (leOfHom (x.map h)) (leOfHom (y.map h))) }
  naturality _ _ _ := by
    ext ⟨_, _⟩
    rfl

/-- A monotone ternary map induces a simplicial map from a triple product of nerves. -/
private def nerveProd3Map {P Q R T : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    [PartialOrder T] (f : P → Q → R → T)
    (hf : ∀ ⦃p₁ p₂ : P⦄ ⦃q₁ q₂ : Q⦄ ⦃r₁ r₂ : R⦄,
      p₁ ≤ p₂ → q₁ ≤ q₂ → r₁ ≤ r₂ → f p₁ q₁ r₁ ≤ f p₂ q₂ r₂) :
    nerve P ⊗ (nerve Q ⊗ nerve R) ⟶ nerve T where
  app _ := TypeCat.ofHom fun ⟨x, y, z⟩ ↦
    { obj := fun k ↦ f (x.obj k) (y.obj k) (z.obj k)
      map := fun h ↦ homOfLE (hf (leOfHom (x.map h)) (leOfHom (y.map h)) (leOfHom (z.map h))) }
  naturality _ _ _ := by
    ext ⟨_, _, _⟩
    rfl

private def delta1IsoNerveFin2 : (Δ[1] : SSet.{0}) ≅ nerve (Fin 2) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦
        { obj := fun k ↦ stdSimplex.asOrderHom x k
          map := fun h ↦ homOfLE ((stdSimplex.asOrderHom x).monotone (leOfHom h)) }
      invFun := fun F ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun k ↦ F.obj k, fun _ _ h ↦ leOfHom (F.map (homOfLE h))⟩)
      left_inv := fun _ ↦ stdSimplex.ext _ _ fun _ ↦ rfl
      right_inv := fun _ ↦
        CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) })
    (fun _ ↦ by ext _ k; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_comp_iso_iff {K C D : SSet.{0}}
    [C.Quasicategory] [D.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (e : C ≅ D) :
    IsLimitDiagram (q ≫ e.hom) ↔ IsLimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let f : simplicialRightCone K.op ⟶ C.op := oppositeLimitConeDiagram q
  let g : C.op ⟶ D.op := SSet.opFunctor.map e.hom
  have : IsIso g := (SSet.opFunctor.mapIso e).isIso_hom
  have heq : oppositeLimitConeDiagram (q ≫ e.hom) = f ≫ g := by
    dsimp only [oppositeLimitConeDiagram, f, g]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [isLimitDiagram_iff_isColimitDiagram_opposite (K := K) (q ≫ e.hom),
    isLimitDiagram_iff_isColimitDiagram_opposite (K := K) q, heq]
  exact isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso g) f

private theorem exists_limitDiagram_prop {K : SSet.{0}} (p : K ⟶ nerve Prop) :
    ∃ c : simplicialLeftCone K ⟶ nerve Prop,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  let P : Prop := ∀ k, posetNerveEval p k
  let c := (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K Prop).symm
    ⟨(SSet.const (nerveVertex P), p), fun _ k h ↦ h k⟩
  have hinl : simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ c = SSet.const (nerveVertex P) :=
    nervePosetJoinHomEquiv_symm_inl _
  have hinr : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inr _
  have hapex : leftConeApex c = P :=
    congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ nerve Prop ↦
      nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hinl
  refine ⟨c, hinr, ?_⟩
  rw [isLimitDiagram_nerve_iff, hapex]
  change IsGLB (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c))) P
  rw [hinr]
  exact ⟨by rintro _ ⟨k, rfl⟩ h; exact h k, fun Q hQ h k ↦ hQ ⟨k, rfl⟩ h⟩

private theorem admitsFiniteColimits_op_prop : AdmitsFiniteColimits (nerve Prop).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨c, hc, hlim⟩ := exists_limitDiagram_prop p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- Identify the functor `(functionSpaceVertexEquiv A C).symm (e.app (op ⦋0⦌) t)` by evaluating
`uncurry e` at the constant vertex `t`. -/
private theorem functionSpaceVertexEquiv_symm_app_eq {K A C : SSet.{0}}
    (e : K ⟶ (ihom A).obj C) (t : K _⦋0⦌) (F : A ⟶ C)
    (h : lift (𝟙 A) (SSet.const t) ≫ uncurry e = F) :
    (functionSpaceVertexEquiv A C).symm (e.app (op ⦋0⦌) t) = F := by
  rw [Equiv.symm_apply_eq]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have hL : SSet.yonedaEquiv.symm (e.app (op ⦋0⦌) t) = SSet.yonedaEquiv.symm t ≫ e :=
    (SSet.yonedaEquiv_symm_comp t e).symm
  have hR : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{0}) ≫ F := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{0})
  rw [hL, hR, uncurry_natural_left, ← h, ← Category.assoc]
  refine congrArg (· ≫ uncurry e) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
    have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hct : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm t =
        (SSet.const t : A ⊗ (Δ[0] : SSet.{0}) ⟶ K) := by
      rw [SSet.const_comp, h0]
      congr 1
      exact Equiv.apply_symm_apply SSet.yonedaEquiv t
    have hsnd : snd A (Δ[0] : SSet.{0}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      ext
    rw [hsnd, hct]

private theorem nerveProp_edge_le (e : (Δ[1] : SSet.{0}) ⟶ nerve Prop) :
    nerveEquiv (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) →
    nerveEquiv (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have h0 : (SSet.yonedaEquiv e).obj 0 =
      nerveEquiv (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have h := congrArg (fun f ↦ nerveEquiv (SSet.yonedaEquiv f))
      (congrArg (· ≫ e) SSet.stdSimplex.δ_one_eq_const.{0})
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h
  have h1 : (SSet.yonedaEquiv e).obj 1 =
      nerveEquiv (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have h := congrArg (fun f ↦ nerveEquiv (SSet.yonedaEquiv f))
      (congrArg (· ≫ e) SSet.stdSimplex.δ_zero_eq_const.{0})
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h
    exact h
  rw [← h0, ← h1]
  exact leOfHom ((SSet.yonedaEquiv e).map (homOfLE (Fin.zero_le 1)))

/-! ### Concrete two-topos site `LTop = nerve SitePoset` -/

private abbrev propIso : ((nerve Prop).op).op ≅ nerve Prop :=
  SSet.opFunctorCompOpFunctorIso.app (nerve Prop)

private theorem sliceMono (b : Bool) : Monotone (fun P : Prop ↦ SitePoset.mk P b) :=
  fun _ _ h ↦ ⟨h, le_rfl⟩

private def etaleSlice (b : Bool) : ((nerve Prop).op).op ⟶ nerve SitePoset :=
  propIso.hom ≫ nerveMap (sliceMono b).functor

private abbrev Shv := sheavesOnLTop.{0} etaleSlice (nerve Prop)
private abbrev ShvLocal := limitPreservingFunctors.{0} (nerve Prop).op (nerve Prop)

private theorem preservesSmallLimits_propIso_comp {g : Prop → Prop} (hg : Monotone g)
    (htrue : g True) :
    PreservesSmallLimits.{0} (propIso.hom ≫ nerveMap hg.functor) := by
  intro K _ q hq
  let : (nerve Prop).op.Quasicategory := quasicategory_op
  let : ((nerve Prop).op).op.Quasicategory := quasicategory_op
  have hq' : IsLimitDiagram (K := K) (q ≫ propIso.hom) :=
    (isLimitDiagram_comp_iso_iff q propIso).2 hq
  have hqglb := (isLimitDiagram_nerve_iff (K := K) (q ≫ propIso.hom)).1 hq'
  suffices IsLimitDiagram (K := K) ((q ≫ propIso.hom) ≫ nerveMap hg.functor) from
    (Category.assoc q propIso.hom (nerveMap hg.functor)) ▸ this
  refine (isLimitDiagram_nerve_iff (K := K) ((q ≫ propIso.hom) ≫ nerveMap hg.functor)).2 ?_
  have hapex : leftConeApex ((q ≫ propIso.hom) ≫ nerveMap hg.functor) =
      g (leftConeApex (q ≫ propIso.hom)) := rfl
  rw [hapex]
  constructor
  · rintro _ ⟨k, rfl⟩
    exact hg (hqglb.1 ⟨k, rfl⟩)
  · intro R hR hRt
    by_cases hA : leftConeApex (q ≫ propIso.hom)
    · have : leftConeApex (q ≫ propIso.hom) = True := eq_true hA
      rw [this]
      exact htrue
    · have hnot : ¬ ∀ k, posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫
          q ≫ propIso.hom) k := by
        intro hall
        have hT : True ≤ leftConeApex (q ≫ propIso.hom) :=
          hqglb.2 (by rintro _ ⟨k, rfl⟩ _; exact hall k)
        exact hA (hT trivial)
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      have hkf : posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫
          q ≫ propIso.hom) k = False := eq_false hk
      have hAf : leftConeApex (q ≫ propIso.hom) = False := eq_false hA
      rw [hAf, ← hkf]
      exact hR ⟨k, rfl⟩ hRt

/-! ### Positive and negative sheaf witnesses (HTT Notation 6.3.5.19) -/

private def nonSheafFun : SitePoset → Prop := fun _ ↦ False
private def sheaf0Fun : SitePoset → Prop := fun p ↦ p.prop
private def sheaf1Fun : SitePoset → Prop := fun p ↦ p.prop ∨ p.flag = true
private def sheaf2Fun : SitePoset → Prop := fun _ ↦ True

private theorem nonSheafFun_mono : Monotone nonSheafFun := fun _ _ _ h ↦ h
private theorem sheaf0Fun_mono : Monotone sheaf0Fun := fun _ _ h ↦ h.1
private theorem sheaf1Fun_mono : Monotone sheaf1Fun := by
  rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ ⟨hp, hb⟩ (h | h)
  · exact Or.inl (hp h)
  · subst h
    exact Or.inr (Bool.eq_true_of_true_le hb)
private theorem sheaf2Fun_mono : Monotone sheaf2Fun := fun _ _ _ _ ↦ trivial

private theorem nerveMap_comp_poset {P Q R : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    {f : P → Q} {g : Q → R} (hf : Monotone f) (hg : Monotone g) :
    nerveMap hf.functor ≫ nerveMap hg.functor = nerveMap (hg.comp hf).functor := by
  ext d x
  rfl

/-- **Positive witnesses for HTT Notation 6.3.5.19**: `sheaf0`, `sheaf1`, and `sheaf2` are
topos-presheaf sheaves on `LTop = nerve SitePoset`. -/
theorem isToposPresheafSheaf_sheaf0 :
    IsToposPresheafSheaf.{0} etaleSlice (nerveMap sheaf0Fun_mono.functor) := by
  intro b
  have hcomp : restrictToTopos (etaleSlice b) (nerveMap sheaf0Fun_mono.functor) =
      propIso.hom ≫ nerveMap (sheaf0Fun_mono.comp (sliceMono b)).functor := by
    rw [restrictToTopos, etaleSlice, Category.assoc, nerveMap_comp_poset]
  rw [hcomp]
  exact preservesSmallLimits_propIso_comp (sheaf0Fun_mono.comp (sliceMono b)) trivial

theorem isToposPresheafSheaf_sheaf1 :
    IsToposPresheafSheaf.{0} etaleSlice (nerveMap sheaf1Fun_mono.functor) := by
  intro b
  have hcomp : restrictToTopos (etaleSlice b) (nerveMap sheaf1Fun_mono.functor) =
      propIso.hom ≫ nerveMap (sheaf1Fun_mono.comp (sliceMono b)).functor := by
    rw [restrictToTopos, etaleSlice, Category.assoc, nerveMap_comp_poset]
  rw [hcomp]
  exact preservesSmallLimits_propIso_comp (sheaf1Fun_mono.comp (sliceMono b)) (Or.inl trivial)

theorem isToposPresheafSheaf_sheaf2 :
    IsToposPresheafSheaf.{0} etaleSlice (nerveMap sheaf2Fun_mono.functor) := by
  intro b
  have hcomp : restrictToTopos (etaleSlice b) (nerveMap sheaf2Fun_mono.functor) =
      propIso.hom ≫ nerveMap (sheaf2Fun_mono.comp (sliceMono b)).functor := by
    rw [restrictToTopos, etaleSlice, Category.assoc, nerveMap_comp_poset]
  rw [hcomp]
  exact preservesSmallLimits_propIso_comp (sheaf2Fun_mono.comp (sliceMono b)) trivial

/-- **Negative witness for HTT Notation 6.3.5.19**: the constant `False` presheaf fails to preserve
the empty limit, hence is not a sheaf. -/
theorem not_isToposPresheafSheaf_nonSheaf :
    ¬ IsToposPresheafSheaf.{0} etaleSlice (nerveMap nonSheafFun_mono.functor) := by
  intro h
  let : (nerve Prop).op.Quasicategory := quasicategory_op
  let : ((nerve Prop).op).op.Quasicategory := quasicategory_op
  let emptyK : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
  have hEmpty : IsEmpty (emptyK _⦋0⦌) := ⟨fun x ↦ x.2⟩
  let qProp : simplicialLeftCone emptyK ⟶ nerve Prop := SSet.const (nerveVertex True)
  let q : simplicialLeftCone emptyK ⟶ ((nerve Prop).op).op := qProp ≫ propIso.inv
  have hqProp : IsLimitDiagram (K := emptyK) qProp :=
    (isLimitDiagram_nerve_iff (K := emptyK) qProp).2
      ⟨fun _ ⟨k, _⟩ ↦ hEmpty.elim k, fun R _ _ ↦ trivial⟩
  have hq : IsLimitDiagram (K := emptyK) q :=
    (isLimitDiagram_comp_iso_iff q propIso).1
      (by
        have hqeq : q ≫ propIso.hom = qProp := by
          simp only [q, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hqeq.symm ▸ hqProp)
  have hlim : IsLimitDiagram (K := emptyK)
      (q ≫ restrictToTopos (etaleSlice false) (nerveMap nonSheafFun_mono.functor)) :=
    h false q hq
  have hcomp : q ≫ restrictToTopos (etaleSlice false) (nerveMap nonSheafFun_mono.functor) =
      qProp ≫ nerveMap (nonSheafFun_mono.comp (sliceMono false)).functor := by
    calc q ≫ restrictToTopos (etaleSlice false) (nerveMap nonSheafFun_mono.functor)
        = (qProp ≫ propIso.inv) ≫ propIso.hom ≫
            (nerveMap (sliceMono false).functor ≫ nerveMap nonSheafFun_mono.functor) := by
          simp only [q, restrictToTopos, etaleSlice, Category.assoc]
      _ = qProp ≫ nerveMap (nonSheafFun_mono.comp (sliceMono false)).functor := by
          rw [nerveMap_comp_poset, Category.assoc, Iso.inv_hom_id_assoc]
  have hlim' := (isLimitDiagram_nerve_iff (K := emptyK)
    (qProp ≫ nerveMap (nonSheafFun_mono.comp (sliceMono false)).functor)).1 (hcomp ▸ hlim)
  have hTrue : True ≤ leftConeApex
      (qProp ≫ nerveMap (nonSheafFun_mono.comp (sliceMono false)).functor) :=
    hlim'.2 fun _ ⟨k, _⟩ ↦ hEmpty.elim k
  exact hTrue trivial

/-! ### Concrete `UniversalMorphismSystem` on `sheavesOnLTop` -/

/-- The simplicial homotopy `((nerve Prop).op).op ⊗ Δ[1] ⟶ nerve SitePoset` connecting
`etaleSlice false` to `etaleSlice true`. -/
private def sliceHomotopy :
    ((nerve Prop).op).op ⊗ (Δ[1] : SSet.{0}) ⟶ nerve SitePoset :=
  (propIso.hom ⊗ₘ delta1IsoNerveFin2.hom) ≫
    nerveProdMap (fun P (t : Fin 2) ↦ SitePoset.mk P (decide (t = 1))) (by
      intro P₁ P₂ t₁ t₂ hP ht
      refine ⟨hP, ?_⟩
      cases h1 : t₁ using Fin.cases with
      | zero => simp
      | succ i =>
        fin_cases i
        have h2 : t₂ = 1 := le_antisymm (Fin.le_last _) (by simpa [h1] using ht)
        simp [h2])

private theorem sliceHomotopy_zero : SSet.ι₀ ≫ sliceHomotopy = etaleSlice false := by
  ext d x
  rfl

private theorem sliceHomotopy_one : SSet.ι₁ ≫ sliceHomotopy = etaleSlice true := by
  ext d x
  rfl

private def comparisonAmbient :
    (Shv : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ (ihom ((nerve Prop).op).op).obj (nerve Prop) :=
  curry (lift
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ sliceHomotopy)
    (snd _ _ ≫ fst _ _ ≫ Shv.ι) ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop))

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonAmbient_zero :
    SSet.ι₀ ≫ comparisonAmbient =
      UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) false ≫
        ShvLocal.ι := by
  rw [sheafRestriction_ι]
  apply uncurry_injective
  rw [uncurry_natural_left, comparisonAmbient, uncurry_curry, uncurry_natural_left]
  have hpre : uncurry ((pre (etaleSlice false)).app (nerve Prop)) =
      (etaleSlice false ▷ (ihom (nerve SitePoset)).obj (nerve Prop)) ≫
        (ihom.ev (nerve SitePoset)).app (nerve Prop) := by
    rw [← Category.id_comp ((pre (etaleSlice false)).app (nerve Prop)),
      uncurry_pre_app, uncurry_id_eq_ev]
  rw [hpre, ← Category.assoc ((nerve Prop).op.op ◁ SSet.ι₀),
    ← Category.assoc ((nerve Prop).op.op ◁ (sheavesOnLTop etaleSlice (nerve Prop)).ι)]
  refine congrArg (· ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc,
      ← Category.assoc, ← sliceHomotopy_zero, ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ sliceHomotopy) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀_fst]
    · simp [SSet.ι₀_snd, SSet.comp_const]
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonAmbient_one :
    SSet.ι₁ ≫ comparisonAmbient =
      UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) true ≫
        ShvLocal.ι := by
  rw [sheafRestriction_ι]
  apply uncurry_injective
  rw [uncurry_natural_left, comparisonAmbient, uncurry_curry, uncurry_natural_left]
  have hpre : uncurry ((pre (etaleSlice true)).app (nerve Prop)) =
      (etaleSlice true ▷ (ihom (nerve SitePoset)).obj (nerve Prop)) ≫
        (ihom.ev (nerve SitePoset)).app (nerve Prop) := by
    rw [← Category.id_comp ((pre (etaleSlice true)).app (nerve Prop)),
      uncurry_pre_app, uncurry_id_eq_ev]
  rw [hpre, ← Category.assoc ((nerve Prop).op.op ◁ SSet.ι₁),
    ← Category.assoc ((nerve Prop).op.op ◁ (sheavesOnLTop etaleSlice (nerve Prop)).ι)]
  refine congrArg (· ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc,
      ← Category.assoc, ← sliceHomotopy_one, ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ sliceHomotopy) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁_fst]
    · simp [SSet.ι₁_snd, SSet.comp_const]
  · simp

private theorem delta1_vertex_cases (t : (Δ[1] : SSet.{0}) _⦋0⦌) :
    t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
  rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv t) with h | ⟨i, h⟩
  · left
    exact stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
  · right
    fin_cases i
    exact stdSimplex.obj₀Equiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)

private def comparisonMap : (Shv : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ (ShvLocal : SSet.{0}) :=
  Subcomplex.lift comparisonAmbient (by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨F, t⟩
    rcases delta1_vertex_cases t with rfl | rfl
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app comparisonAmbient_zero (op ⦋0⦌)) F
      change comparisonAmbient.app (op ⦋0⦌) (F, stdSimplex.obj₀Equiv.symm 0) =
        ((UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) false).app
          (op ⦋0⦌) F).val at h
      exact (mem_fullSubcategory_obj_zero _ _).1 (h ▸
        ((UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) false).app
          (op ⦋0⦌) F).property)
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app comparisonAmbient_one (op ⦋0⦌)) F
      change comparisonAmbient.app (op ⦋0⦌) (F, stdSimplex.obj₀Equiv.symm 1) =
        ((UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) true).app
          (op ⦋0⦌) F).val at h
      exact (mem_fullSubcategory_obj_zero _ _).1 (h ▸
        ((UniversalToposSheafMorphisms.sheafRestriction.{0} etaleSlice (nerve Prop) true).app
          (op ⦋0⦌) F).property))

private theorem comparisonMap_ι : comparisonMap ≫ ShvLocal.ι = comparisonAmbient :=
  Subcomplex.lift_ι _ _

/-- Concrete `UniversalMorphismSystem` instantiated directly on `sheavesOnLTop` via
`UniversalMorphismSystem.ofSheavesOnLTop`. -/
abbrev concreteSystem : UniversalMorphismSystem.{0, 0} :=
  UniversalMorphismSystem.ofSheavesOnLTop.{0} etaleSlice admitsFiniteColimits_op_prop
    (J := PUnit) (fun _ ↦ false) (fun _ ↦ true)
    (fun _ ↦ 𝟙 (ShvLocal : SSet.{0}))
    (fun _ ↦ isLeftExact_of_isIso _)
    (fun _ ↦ comparisonMap)
    (fun _ ↦ by
      apply (cancel_mono ShvLocal.ι).1
      rw [Category.assoc, Category.comp_id, comparisonMap_ι, comparisonAmbient_zero])
    (fun _ ↦ by
      apply (cancel_mono ShvLocal.ι).1
      rw [Category.assoc, comparisonMap_ι, comparisonAmbient_one])

/-! ### Constructing edges, 2-simplices, and squares in `sheavesOnLTop` -/

private def mkSheafEdgeAmbient {f g : SitePoset → Prop} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x → g x) :
    (Δ[1] : SSet.{0}) ⟶ (ihom (nerve SitePoset)).obj (nerve Prop) :=
  curry ((𝟙 (nerve SitePoset) ⊗ₘ delta1IsoNerveFin2.hom) ≫
    nerveProdMap (fun x (t : Fin 2) ↦ if t = 0 then f x else g x) (by
      intro x y t₁ t₂ hxy ht
      cases h1 : t₁ using Fin.cases with
      | zero =>
        cases h2 : t₂ using Fin.cases with
        | zero => simpa [h1, h2] using hf hxy
        | succ j => fin_cases j; simpa [h1, h2] using fun hp ↦ hfg y (hf hxy hp)
      | succ i =>
        fin_cases i
        have h2 : t₂ = 1 := le_antisymm (Fin.le_last _) (by simpa [h1] using ht)
        simpa [h1, h2] using hg hxy))

private def mkSheafEdge {f g : SitePoset → Prop} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x → g x)
    (hsf : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hf.functor))
    (hsg : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hg.functor)) :
    (Δ[1] : SSet.{0}) ⟶ (Shv : SSet.{0}) :=
  Subcomplex.lift (mkSheafEdgeAmbient hf hg hfg) (by
    apply range_le_fullSubcategory_of_vertices
    intro t
    change IsToposPresheafSheaf.{0} etaleSlice
      ((functionSpaceVertexEquiv (nerve SitePoset) (nerve Prop)).symm
        ((mkSheafEdgeAmbient hf hg hfg).app (op ⦋0⦌) t))
    rcases delta1_vertex_cases t with rfl | rfl
    · rw [functionSpaceVertexEquiv_symm_app_eq (mkSheafEdgeAmbient hf hg hfg)
        (stdSimplex.obj₀Equiv.symm 0) (nerveMap hf.functor)
        (by dsimp only [mkSheafEdgeAmbient]; rw [uncurry_curry]; ext d x; rfl)]
      exact hsf
    · rw [functionSpaceVertexEquiv_symm_app_eq (mkSheafEdgeAmbient hf hg hfg)
        (stdSimplex.obj₀Equiv.symm 1) (nerveMap hg.functor)
        (by dsimp only [mkSheafEdgeAmbient]; rw [uncurry_curry]; ext d x; rfl)]
      exact hsg)

private theorem mkSheafEdge_ι {f g : SitePoset → Prop} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x → g x)
    (hsf : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hf.functor))
    (hsg : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hg.functor)) :
    mkSheafEdge hf hg hfg hsf hsg ≫ Shv.ι = mkSheafEdgeAmbient hf hg hfg :=
  Subcomplex.lift_ι _ _

/-- Evaluating a square in `nerve Prop` at its four corners characterizes pullback squares. -/
private theorem isPullbackSquare_nerveProp_iff (s : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve Prop) :
    IsPullbackSquare s ↔
      (nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) ↔
        nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 0 1))) := by
  rw [IsPullbackSquare, isLimitDiagram_nerve_iff]
  let a := nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 0 0))
  let b := nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 1 0))
  let c := nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 0 1))
  let d := nerveEquiv (s.app (op ⦋0⦌) (squareShapeVertex 1 1))
  have hle_b : a → b := nerveProp_edge_le (SSet.ι₀ ≫ s)
  have hle_c : a → c :=
    nerveProp_edge_le (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{0}) ≫ s)
  have hle_bd : b → d :=
    nerveProp_edge_le (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{0}) ≫ s)
  have hpt_of_leg : ∀ (leg : (Δ[1] : SSet.{0}) ⟶ (Λ[2, 2] : SSet.{0})) (j : Fin 2)
      (k : Fin 3)
      (hj : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        ⟨stdSimplex.obj₀Equiv.symm k, by rw [horn_obj_zero]; trivial⟩)
      (p q : Fin 2)
      (hpq : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ leg ≫
        productSquareCospan ≫ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom =
        SSet.const (squareShapeVertex p q)),
      horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm k, by rw [horn_obj_zero]; trivial⟩) =
        squareShapeVertex p q := by
    intro leg j k hj p q hpq
    rw [horn22LeftConeIsoSquare_hom_eq]
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hpq (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have hrhs : (SSet.const (squareShapeVertex p q) : (Δ[0] : SSet.{0}) ⟶ _).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = squareShapeVertex p q :=
      Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)
    have hpc : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ leg ≫
        productSquareCospan ≫ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom =
        (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ leg ≫
        simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom := by
      rw [← productSquareCospan_eq_assoc]
      rfl
    rw [hpc] at h2
    have hc : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm j :=
      stdSimplex.ext _ _ fun _ ↦ rfl
    change (β_ (Δ[1] : SSet.{0}) Δ[1]).hom.app (op ⦋0⦌)
      (cospanConeProductIso.hom.app (op ⦋0⦌)
        ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
          (leg.app (op ⦋0⦌)
            ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))))) = _ at h2
    rw [hc, hj, hrhs] at h2
    exact h2
  have hpt0 : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩) = squareShapeVertex 1 0 :=
    hpt_of_leg SSet.horn₂₂.ι₀₂ 0 0 rfl 1 0 (by
      rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro i; fin_cases i; rfl)
  have hpt1 : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩) = squareShapeVertex 0 1 :=
    hpt_of_leg SSet.horn₂₂.ι₁₂ 0 1 rfl 0 1 (by
      rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro i; fin_cases i; rfl)
  have hpt2 : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩) = squareShapeVertex 1 1 :=
    hpt_of_leg SSet.horn₂₂.ι₀₂ 1 2 rfl 1 1 (by
      rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
      apply SSet.yonedaEquiv.injective; apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext; intro i; fin_cases i; rfl)
  have hapex_pt : horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 0 0 := by
    let v := horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    have hv_cases : v = squareShapeVertex 0 0 ∨ v = squareShapeVertex 1 0 ∨
        v = squareShapeVertex 0 1 ∨ v = squareShapeVertex 1 1 := by
      rcases v with ⟨x, y⟩
      rcases delta1_vertex_cases x with hx | hx <;> rcases delta1_vertex_cases y with hy | hy
      · exact Or.inl (Prod.ext hx hy)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
      · exact Or.inr (Or.inl (Prod.ext hx hy))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
    have hinj : Function.Injective (horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)) := by
      intro u w huw
      have h1 := congrArg (horn22LeftConeIsoSquare.{0}.inv.app (op ⦋0⦌)) huw
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app horn22LeftConeIsoSquare.{0}.hom_inv_id (op ⦋0⦌))
      exact (h2 u).symm.trans (h1.trans (h2 w))
    have hdisj : ∀ k : (Λ[2, 2] : SSet.{0}) _⦋0⦌,
        (simplicialJoinInl (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) ≠
        (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌) k := by
      intro k heq
      let pq : { pq : ((Δ[0] : SSet.{0}) ⟶ nerve Prop) × ((Λ[2, 2] : SSet.{0}) ⟶ nerve Prop) //
          ∀ (a : (Δ[0] : SSet.{0}) _⦋0⦌) (b : (Λ[2, 2] : SSet.{0}) _⦋0⦌),
            posetNerveEval pq.1 a ≤ posetNerveEval pq.2 b } :=
        ⟨(SSet.const (nerveVertex False), SSet.const (nerveVertex True)), fun _ _ _ ↦ trivial⟩
      let sep : simplicialJoin (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ⟶ nerve Prop :=
        (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) Prop).symm pq
      have hL : nerveEquiv (sep.app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) = False := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (nervePosetJoinHomEquiv_symm_inl pq) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        exact congrArg nerveEquiv h
      have hR : nerveEquiv (sep.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌) k)) = True := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (nervePosetJoinHomEquiv_symm_inr pq) (op ⦋0⦌)) k
        exact congrArg nerveEquiv h
      have hFT : False = True :=
        hL.symm.trans ((congrArg (fun x ↦ nerveEquiv (sep.app (op ⦋0⦌) x)) heq).trans hR)
      exact hFT.symm ▸ trivial
    rcases hv_cases with h | h | h | h
    · exact h
    · exact absurd (hinj (h.trans hpt0.symm)) (hdisj _)
    · exact absurd (hinj (h.trans hpt1.symm)) (hdisj _)
    · exact absurd (hinj (h.trans hpt2.symm)) (hdisj _)
  have hapex : leftConeApex (horn22LeftConeIsoSquare.hom ≫ s) = a := by
    change nerveEquiv (s.app (op ⦋0⦌) (horn22LeftConeIsoSquare.{0}.hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) = a
    rw [hapex_pt]
  have hverts : ∀ k : (Λ[2, 2] : SSet.{0}) _⦋0⦌,
      posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫
        horn22LeftConeIsoSquare.hom ≫ s) k = b ∨
      posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫
        horn22LeftConeIsoSquare.hom ≫ s) k = c ∨
      posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫
        horn22LeftConeIsoSquare.hom ≫ s) k = d := by
    intro k
    have hk : k.1 = stdSimplex.obj₀Equiv.symm 0 ∨
        k.1 = stdSimplex.obj₀Equiv.symm 1 ∨ k.1 = stdSimplex.obj₀Equiv.symm 2 := by
      cases hi : stdSimplex.obj₀Equiv k.1 using Fin.cases with
      | zero =>
        left
        exact stdSimplex.obj₀Equiv.injective (hi.trans (Equiv.apply_symm_apply _ _).symm)
      | succ i =>
        cases hi2 : i using Fin.cases with
        | zero =>
          right; left
          exact stdSimplex.obj₀Equiv.injective
            ((hi.trans (congrArg Fin.succ hi2)).trans (Equiv.apply_symm_apply _ _).symm)
        | succ j =>
          fin_cases j
          right; right
          exact stdSimplex.obj₀Equiv.injective
            ((hi.trans (congrArg Fin.succ hi2)).trans (Equiv.apply_symm_apply _ _).symm)
    rcases hk with h0 | h1 | h2
    · left
      have hk0 : k = ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext h0
      rw [hk0]; exact congrArg (fun p ↦ nerveEquiv (s.app (op ⦋0⦌) p)) hpt0
    · right; left
      have hk1 : k = ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext h1
      rw [hk1]; exact congrArg (fun p ↦ nerveEquiv (s.app (op ⦋0⦌) p)) hpt1
    · right; right
      have hk2 : k = ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext h2
      rw [hk2]; exact congrArg (fun p ↦ nerveEquiv (s.app (op ⦋0⦌) p)) hpt2
  have hb_mem : b ∈ Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0})
      (Λ[2, 2] : SSet.{0}) ≫ horn22LeftConeIsoSquare.hom ≫ s)) :=
    ⟨⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩,
      congrArg (fun p ↦ nerveEquiv (s.app (op ⦋0⦌) p)) hpt0⟩
  have hc_mem : c ∈ Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0})
      (Λ[2, 2] : SSet.{0}) ≫ horn22LeftConeIsoSquare.hom ≫ s)) :=
    ⟨⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩,
      congrArg (fun p ↦ nerveEquiv (s.app (op ⦋0⦌) p)) hpt1⟩
  rw [hapex]
  constructor
  · intro hglb
    refine ⟨fun ha ↦ ⟨hle_b ha, hle_c ha⟩, fun ⟨hb, hc⟩ ↦ ?_⟩
    have hR : (b ∧ c) ≤ a := hglb.2 (by
      rintro _ ⟨k, rfl⟩ ⟨hb', hc'⟩
      rcases hverts k with hk | hk | hk
      · rw [hk]; exact hb'
      · rw [hk]; exact hc'
      · rw [hk]; exact hle_bd hb')
    exact hR ⟨hb, hc⟩
  · intro hiff
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩ ha
      rcases hverts k with hk | hk | hk
      · rw [hk]; exact hle_b ha
      · rw [hk]; exact hle_c ha
      · rw [hk]; exact hle_bd (hle_b ha)
    · intro R hR hRt
      exact hiff.2 ⟨hR hb_mem hRt, hR hc_mem hRt⟩

/-- Evaluate the induced square of `mkSheafEdge` at a corner `(x, y)` over a vertex `a`. -/
private theorem concreteSystem_inducedSquare_mkSheafEdge_eval
    {f g : SitePoset → Prop} (hf : Monotone f) (hg : Monotone g) (hfg : ∀ x, f x → g x)
    (hsf : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hf.functor))
    (hsg : IsToposPresheafSheaf.{0} etaleSlice (nerveMap hg.functor))
    (a : ((nerve Prop).op).op _⦋0⦌) (x y : Fin 2) :
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit (mkSheafEdge hf hg hfg hsf hsg) ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex x y)) =
      if x = 0 then f (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1)))
      else g (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1))) := by
  have hcomp : concreteSystem.inducedSquare PUnit.unit (mkSheafEdge hf hg hfg hsf hsg) ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop) =
      lift (SSet.const a) (mkSheafEdge hf hg hfg hsf hsg ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ sliceHomotopy)
          (snd _ _ ≫ fst _ _ ≫ Shv.ι) ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop) := by
    change ((mkSheafEdge hf hg hfg hsf hsg ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ comparisonMap) ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop) = _
    rw [Category.assoc, ← Category.assoc comparisonMap, comparisonMap_ι, ← Category.assoc,
      comp_evalAtVertex, uncurry_natural_left, comparisonAmbient, uncurry_curry,
      lift_whiskerLeft_assoc, Category.id_comp]
  rw [hcomp]
  have hev : (lift (SSet.const a) (mkSheafEdge hf hg hfg hsf hsg ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ sliceHomotopy)
        (snd _ _ ≫ fst _ _ ≫ Shv.ι) ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop)) =
      lift (lift (SSet.const a) (snd (Δ[1] : SSet.{0}) Δ[1]) ≫ sliceHomotopy)
        (fst (Δ[1] : SSet.{0}) Δ[1]) ≫ uncurry (mkSheafEdgeAmbient hf hg hfg) := by
    have hnat : lift (lift (SSet.const a) (snd (Δ[1] : SSet.{0}) Δ[1]) ≫ sliceHomotopy)
          (fst (Δ[1] : SSet.{0}) Δ[1] ≫ mkSheafEdge hf hg hfg hsf hsg ≫ Shv.ι) ≫
          (ihom.ev (nerve SitePoset)).app (nerve Prop) =
        lift (lift (SSet.const a) (snd (Δ[1] : SSet.{0}) Δ[1]) ≫ sliceHomotopy)
          (fst (Δ[1] : SSet.{0}) Δ[1]) ≫ uncurry (mkSheafEdgeAmbient hf hg hfg) := by
      rw [mkSheafEdge_ι, uncurry_eq, lift_whiskerLeft_assoc]
    rw [← hnat, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev (nerve SitePoset)).app (nerve Prop)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc]
      refine congrArg (· ≫ sliceHomotopy) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [hev, mkSheafEdgeAmbient, uncurry_curry]
  rfl

/-- The concrete universal morphism `edge02 : F₀ ⟶ F₂` in `sheavesOnLTop`. -/
def edge02 : (Δ[1] : SSet.{0}) ⟶ (Shv : SSet.{0}) :=
  mkSheafEdge sheaf0Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf2

/-- The concrete universal morphism `edge01 : F₀ ⟶ F₁` in `sheavesOnLTop`. -/
def edge01 : (Δ[1] : SSet.{0}) ⟶ (Shv : SSet.{0}) :=
  mkSheafEdge sheaf0Fun_mono sheaf1Fun_mono (fun _ h ↦ Or.inl h)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf1

/-- The concrete non-universal morphism `edge12 : F₁ ⟶ F₂` in `sheavesOnLTop`. -/
def edge12 : (Δ[1] : SSet.{0}) ⟶ (Shv : SSet.{0}) :=
  mkSheafEdge sheaf1Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial)
    isToposPresheafSheaf_sheaf1 isToposPresheafSheaf_sheaf2

private theorem edge02_ι :
    edge02 ≫ Shv.ι = mkSheafEdgeAmbient sheaf0Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial) :=
  mkSheafEdge_ι sheaf0Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf2

private theorem edge01_ι :
    edge01 ≫ Shv.ι = mkSheafEdgeAmbient sheaf0Fun_mono sheaf1Fun_mono (fun _ h ↦ Or.inl h) :=
  mkSheafEdge_ι sheaf0Fun_mono sheaf1Fun_mono (fun _ h ↦ Or.inl h)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf1

private theorem eval_edge02 (a : ((nerve Prop).op).op _⦋0⦌) (x y : Fin 2) :
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge02 ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex x y)) =
      if x = 0 then sheaf0Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1)))
      else sheaf2Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1))) :=
  concreteSystem_inducedSquare_mkSheafEdge_eval sheaf0Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf2 a x y

private theorem eval_edge01 (a : ((nerve Prop).op).op _⦋0⦌) (x y : Fin 2) :
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge01 ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex x y)) =
      if x = 0 then sheaf0Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1)))
      else sheaf1Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1))) :=
  concreteSystem_inducedSquare_mkSheafEdge_eval sheaf0Fun_mono sheaf1Fun_mono (fun _ h ↦ Or.inl h)
    isToposPresheafSheaf_sheaf0 isToposPresheafSheaf_sheaf1 a x y

private theorem eval_edge12 (a : ((nerve Prop).op).op _⦋0⦌) (x y : Fin 2) :
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge12 ≫
      ShvLocal.ι ≫ evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex x y)) =
      if x = 0 then sheaf1Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1)))
      else sheaf2Fun (SitePoset.mk (nerveEquiv (propIso.hom.app (op ⦋0⦌) a)) (decide (y = 1))) :=
  concreteSystem_inducedSquare_mkSheafEdge_eval sheaf1Fun_mono sheaf2Fun_mono (fun _ _ ↦ trivial)
    isToposPresheafSheaf_sheaf1 isToposPresheafSheaf_sheaf2 a x y

/-- **Positive witness (non-equivalence universal morphism)**: `edge02 : F₀ ⟶ F₂` is universal. -/
theorem isUniversalMorphism_edge02 : IsUniversalMorphism concreteSystem edge02 := by
  rintro ⟨⟩
  refine (isPullbackSquare_limitPreservingFunctors_iff.{0}
    admitsFiniteColimits_op_prop _).2 fun a ↦ ?_
  rw [isPullbackSquare_nerveProp_iff]
  change (nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge02 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 0 0)) ↔
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge02 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge02 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 0 1)))
  rw [eval_edge02 a 0 0, eval_edge02 a 1 0, eval_edge02 a 0 1]
  dsimp only [sheaf0Fun, sheaf2Fun]
  tauto

/-- **Positive witness (non-equivalence universal morphism)**: `edge01 : F₀ ⟶ F₁` is universal. -/
theorem isUniversalMorphism_edge01 : IsUniversalMorphism concreteSystem edge01 := by
  rintro ⟨⟩
  refine (isPullbackSquare_limitPreservingFunctors_iff.{0}
    admitsFiniteColimits_op_prop _).2 fun a ↦ ?_
  rw [isPullbackSquare_nerveProp_iff]
  change (nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge01 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 0 0)) ↔
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge01 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge01 ≫ ShvLocal.ι ≫
      evalAtVertex a (nerve Prop)).app (op ⦋0⦌) (squareShapeVertex 0 1)))
  rw [eval_edge01 a 0 0, eval_edge01 a 1 0, eval_edge01 a 0 1]
  dsimp only [sheaf0Fun, sheaf1Fun]
  tauto

/-- `edge01` is genuinely not an equivalence (its evaluation at `(False, true)` maps `False` to
`True`). -/
theorem not_isEquivalenceEdge_edge01 : ¬ IsEquivalenceEdge edge01 := by
  intro he
  let ev : (Shv : SSet.{0}) ⟶ nerve Prop :=
    Shv.ι ≫ evalAtVertex (nerveVertex (SitePoset.mk False true)) (nerve Prop)
  have h1 : IsEquivalenceEdge (edge01 ≫ ev) :=
    IsEquivalenceEdge.comp_functor he ev
  have : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (edge01 ≫ ev)))) := h1
  let invHom := inv (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (edge01 ≫ ev))))
  obtain ⟨eInv, _⟩ := HigherToposTheory.SliceClassification.exists_homMk_eq invHom
  have hsrc : eInv.edge.obj 0 =
      nerveEquiv ((nerve Prop).δ 0 (SSet.yonedaEquiv (edge01 ≫ ev))) :=
    congrArg nerveEquiv eInv.src_eq
  have htgt : eInv.edge.obj 1 =
      nerveEquiv ((nerve Prop).δ 1 (SSet.yonedaEquiv (edge01 ≫ ev))) :=
    congrArg nerveEquiv eInv.tgt_eq
  have hle : eInv.edge.obj 0 → eInv.edge.obj 1 :=
    leOfHom (eInv.edge.map (homOfLE (Fin.zero_le 1)))
  rw [hsrc, htgt] at hle
  have h0 : nerveEquiv ((nerve Prop).δ 0 (SSet.yonedaEquiv (edge01 ≫ ev))) =
      (False ∨ true = true) := by
    have hcomp : stdSimplex.δ (0 : Fin 2) ≫ edge01 ≫ ev =
        SSet.const (nerveVertex (False ∨ true = true)) := by
      dsimp only [ev]
      rw [← Category.assoc edge01, edge01_ι, ← Category.assoc,
        comp_evalAtVertex, uncurry_natural_left]
      dsimp only [mkSheafEdgeAmbient]
      rw [uncurry_curry]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply nerveEquiv.injective
      rfl
    have hy := congrArg (fun f ↦ nerveEquiv (SSet.yonedaEquiv f)) hcomp
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hy
    exact hy
  have h1' : nerveEquiv ((nerve Prop).δ 1 (SSet.yonedaEquiv (edge01 ≫ ev))) = False := by
    have hcomp : stdSimplex.δ (1 : Fin 2) ≫ edge01 ≫ ev =
        SSet.const (nerveVertex False) := by
      dsimp only [ev]
      rw [← Category.assoc edge01, edge01_ι, ← Category.assoc,
        comp_evalAtVertex, uncurry_natural_left]
      dsimp only [mkSheafEdgeAmbient]
      rw [uncurry_curry]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply nerveEquiv.injective
      rfl
    have hy := congrArg (fun f ↦ nerveEquiv (SSet.yonedaEquiv f)) hcomp
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hy
    exact hy
  rw [h0, h1'] at hle
  exact hle (Or.inr rfl)

/-- **Negative witness for HTT Definition 6.3.5.22**: `edge12 : F₁ ⟶ F₂` is NOT universal,
because its induced square at `P = False` has corners `(False, True; True, True)`, which is not a
pullback square in `nerve Prop`. -/
theorem not_isUniversalMorphism_edge12 : ¬ IsUniversalMorphism concreteSystem edge12 := by
  intro huniv
  have hpb := (isPullbackSquare_limitPreservingFunctors_iff.{0}
    admitsFiniteColimits_op_prop _).1 (huniv PUnit.unit)
    (propIso.inv.app (op ⦋0⦌) (nerveVertex False))
  rw [isPullbackSquare_nerveProp_iff] at hpb
  change (nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge12 ≫ ShvLocal.ι ≫
      evalAtVertex (propIso.inv.app (op ⦋0⦌) (nerveVertex False)) (nerve Prop)).app (op ⦋0⦌)
        (squareShapeVertex 0 0)) ↔
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge12 ≫ ShvLocal.ι ≫
      evalAtVertex (propIso.inv.app (op ⦋0⦌) (nerveVertex False)) (nerve Prop)).app (op ⦋0⦌)
        (squareShapeVertex 1 0)) ∧
    nerveEquiv ((concreteSystem.inducedSquare PUnit.unit edge12 ≫ ShvLocal.ι ≫
      evalAtVertex (propIso.inv.app (op ⦋0⦌) (nerveVertex False)) (nerve Prop)).app (op ⦋0⦌)
        (squareShapeVertex 0 1))) at hpb
  rw [eval_edge12 _ 0 0, eval_edge12 _ 1 0, eval_edge12 _ 0 1] at hpb
  have hfalse_eval : nerveEquiv (propIso.hom.app (op ⦋0⦌)
      (propIso.inv.app (op ⦋0⦌) (nerveVertex False))) = False := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app propIso.inv_hom_id (op ⦋0⦌))
      (nerveVertex False)
    exact congrArg nerveEquiv h
  rw [hfalse_eval] at hpb
  dsimp only [sheaf1Fun, sheaf2Fun] at hpb
  have : False ∨ false = true := hpb.2 ⟨trivial, Or.inr rfl⟩
  cases this with
  | inl h => exact h
  | inr h => exact Bool.noConfusion h

/-- **Witness for HTT Remark 6.3.5.23 (identities / equivalences)**: every identity morphism on
`sheavesOnLTop` is universal. -/
theorem example_identity_universal (F : (Shv : SSet.{0}) _⦋0⦌) :
    IsUniversalMorphism concreteSystem (SSet.const F) :=
  isUniversalMorphism_const concreteSystem F

/-- **Witness for HTT Remark 6.3.5.23 (composition)**: composing the degenerate identity on `F₀`
with `edge01 : F₀ ⟶ F₁` via a concrete 2-simplex yields a universal morphism. -/
theorem example_composition_universal :
    ∃ σ : (Δ[2] : SSet.{0}) ⟶ (Shv : SSet.{0}),
      stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const ((Shv : SSet.{0}).δ 1 (SSet.yonedaEquiv edge01)) ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = edge01 ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = edge01 ∧
      IsUniversalMorphism concreteSystem (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let σ : (Δ[2] : SSet.{0}) ⟶ (Shv : SSet.{0}) :=
    stdSimplex.{0}.map (SimplexCategory.σ (0 : Fin 2)) ≫ edge01
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.const ((Shv : SSet.{0}).δ 1 (SSet.yonedaEquiv edge01)) := by
    have hcomp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.{0}.map (SimplexCategory.σ (0 : Fin 2)) =
        stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) := by
      refine (CategoryTheory.Functor.map_comp stdSimplex.{0} _ _).symm.trans ?_
      refine Eq.trans ?_ (CategoryTheory.Functor.map_comp stdSimplex.{0} _ _)
      congr 1; ext i; fin_cases i <;> rfl
    dsimp only [σ]
    rw [← Category.assoc, hcomp, Category.assoc]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ edge01 =
        SSet.const ((Shv : SSet.{0}).δ 1 (SSet.yonedaEquiv edge01)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp]
    rw [hδ1, SSet.comp_const]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = edge01 := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hcomp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.{0}.map (SimplexCategory.σ (0 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{0}) := by
      refine (CategoryTheory.Functor.map_comp stdSimplex.{0} _ _).symm.trans ?_
      have : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      rw [this, CategoryTheory.Functor.map_id]
    rw [hcomp, Category.id_comp]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = edge01 := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hcomp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.{0}.map (SimplexCategory.σ (0 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{0}) := by
      refine (CategoryTheory.Functor.map_comp stdSimplex.{0} _ _).symm.trans ?_
      have : (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      rw [this, CategoryTheory.Functor.map_id]
    rw [hcomp, Category.id_comp]
  refine ⟨σ, h2, h0, h1, isUniversalMorphism_comp concreteSystem σ
    (h2.symm ▸ isUniversalMorphism_const concreteSystem _)
    (h0.symm ▸ isUniversalMorphism_edge01)⟩

/-- **Witness for HTT Remark 6.3.5.23 (pullback stability)**: the pullback of the universal
morphism `edge02 : F₀ ⟶ F₂` along the non-universal morphism `edge12 : F₁ ⟶ F₂` is `edge01 : F₀ ⟶ F₁`,
which is universal by `isUniversalMorphism_of_pullback`. -/
theorem example_pullback_universal :
    ∃ sq : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Shv : SSet.{0}),
      IsPullbackSquare sq ∧
      SSet.ι₁ ≫ sq = edge02 ∧
      SSet.ι₀ ≫ sq = edge01 ∧
      IsUniversalMorphism concreteSystem (SSet.ι₀ ≫ sq) := by
  let sqAmb : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (ihom (nerve SitePoset)).obj (nerve Prop) :=
    curry ((𝟙 (nerve SitePoset) ⊗ₘ (delta1IsoNerveFin2.hom ⊗ₘ delta1IsoNerveFin2.hom)) ≫
      nerveProd3Map
        (fun p (x y : Fin 2) ↦
          if x = 0 then sheaf0Fun p
          else if y = 0 then sheaf1Fun p
          else sheaf2Fun p)
        (by
          intro p₁ p₂ x₁ x₂ y₁ y₂ hp hx hy
          cases hax : x₁ using Fin.cases with
          | zero =>
            cases hbx : x₂ using Fin.cases with
            | zero => simpa [hax, hbx] using sheaf0Fun_mono hp
            | succ j =>
              fin_cases j
              cases hby : y₂ using Fin.cases with
              | zero => simpa [hax, hbx, hby, sheaf1Fun, sheaf0Fun] using fun h0 ↦ Or.inl (hp.1 h0)
              | succ k => fin_cases k; simp [sheaf2Fun]
          | succ i =>
            fin_cases i
            have hbx : x₂ = 1 := le_antisymm (Fin.le_last _) (by simpa [hax] using hx)
            cases hay : y₁ using Fin.cases with
            | zero =>
              cases hby : y₂ using Fin.cases with
              | zero => simpa [hax, hbx, hay, hby] using sheaf1Fun_mono hp
              | succ k =>
                fin_cases k
                simp [hbx, sheaf2Fun]
            | succ l =>
              fin_cases l
              have hby : y₂ = 1 := le_antisymm (Fin.le_last _) (by simpa [hay] using hy)
              simp [hbx, hby, sheaf2Fun]))
  let sq : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Shv : SSet.{0}) :=
    Subcomplex.lift sqAmb (by
      apply range_le_fullSubcategory_of_vertices
      intro xy
      change IsToposPresheafSheaf.{0} etaleSlice
        ((functionSpaceVertexEquiv (nerve SitePoset) (nerve Prop)).symm (sqAmb.app (op ⦋0⦌) xy))
      have hxy : xy = squareShapeVertex 0 0 ∨ xy = squareShapeVertex 0 1 ∨
          xy = squareShapeVertex 1 0 ∨ xy = squareShapeVertex 1 1 := by
        rcases xy with ⟨x, y⟩
        rcases delta1_vertex_cases x with rfl | rfl <;> rcases delta1_vertex_cases y with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hxy with rfl | rfl | rfl | rfl
      · rw [functionSpaceVertexEquiv_symm_app_eq sqAmb (squareShapeVertex 0 0)
          (nerveMap sheaf0Fun_mono.functor)
          (by dsimp only [sqAmb]; rw [uncurry_curry]; ext d z; rfl)]
        exact isToposPresheafSheaf_sheaf0
      · rw [functionSpaceVertexEquiv_symm_app_eq sqAmb (squareShapeVertex 0 1)
          (nerveMap sheaf0Fun_mono.functor)
          (by dsimp only [sqAmb]; rw [uncurry_curry]; ext d z; rfl)]
        exact isToposPresheafSheaf_sheaf0
      · rw [functionSpaceVertexEquiv_symm_app_eq sqAmb (squareShapeVertex 1 0)
          (nerveMap sheaf1Fun_mono.functor)
          (by dsimp only [sqAmb]; rw [uncurry_curry]; ext d z; rfl)]
        exact isToposPresheafSheaf_sheaf1
      · rw [functionSpaceVertexEquiv_symm_app_eq sqAmb (squareShapeVertex 1 1)
          (nerveMap sheaf2Fun_mono.functor)
          (by dsimp only [sqAmb]; rw [uncurry_curry]; ext d z; rfl)]
        exact isToposPresheafSheaf_sheaf2)
  have hsq_ι : sq ≫ Shv.ι = sqAmb := Subcomplex.lift_ι _ _
  have hpb : IsPullbackSquare sq := by
    rw [isPullbackSquare_sheavesOnLTop_iff.{0} etaleSlice admitsFiniteColimits_op_prop]
    intro a
    rw [isPullbackSquare_nerveProp_iff]
    have hev : sq ≫ Shv.ι ≫ evalAtVertex a (nerve Prop) =
        lift (SSet.const a) (𝟙 ((Δ[1] : SSet.{0}) ⊗ Δ[1])) ≫ uncurry sqAmb := by
      rw [← Category.assoc, comp_evalAtVertex, hsq_ι]
    rw [hev]
    change (sheaf0Fun (nerveEquiv a) ↔ sheaf1Fun (nerveEquiv a) ∧ sheaf0Fun (nerveEquiv a))
    dsimp only [sheaf0Fun, sheaf1Fun]
    tauto
  have hbot : SSet.ι₁ ≫ sq = edge02 := by
    apply (cancel_mono Shv.ι).1
    apply uncurry_injective
    rw [Category.assoc, hsq_ι, edge02_ι, uncurry_natural_left]
    dsimp only [sqAmb, mkSheafEdgeAmbient]
    rw [uncurry_curry, uncurry_curry]
    ext d x k
    cases h : (stdSimplex.asOrderHom x.2 k : Fin 2) using Fin.cases with
    | zero => rfl
    | succ i => fin_cases i; rfl
  have htop : SSet.ι₀ ≫ sq = edge01 := by
    apply (cancel_mono Shv.ι).1
    apply uncurry_injective
    rw [Category.assoc, hsq_ι, edge01_ι, uncurry_natural_left]
    dsimp only [sqAmb, mkSheafEdgeAmbient]
    rw [uncurry_curry, uncurry_curry]
    ext d x k
    cases h : (stdSimplex.asOrderHom x.2 k : Fin 2) using Fin.cases with
    | zero => rfl
    | succ i => fin_cases i; rfl
  exact ⟨sq, hpb, hbot, htop, isUniversalMorphism_of_pullback concreteSystem hpb
    (hbot.symm ▸ isUniversalMorphism_edge02)⟩

end

end HigherToposTheory.Examples.UniversalToposSheafMorphisms
