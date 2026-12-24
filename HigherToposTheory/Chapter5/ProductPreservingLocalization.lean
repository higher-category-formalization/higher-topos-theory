module

public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import all HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
import HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter5.ProductPreservingPresheaves

/-!
# Product-preserving presheaves form an accessible localization

[HTT Proposition 5.5.8.10 (1), (3),
(5)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525), April 2017, printed pp. 507-509.
Parts (2) and (4) are in `HigherToposTheory.Chapter5.ProductPreservingPresheaves`.

Let `C` be a small ∞-category with finite coproducts. We show that `P_Σ(C)` is an accessible
localization of the presheaves on `C`. HTT deduces this from Lemmas 5.5.4.17, 5.5.4.18 and 5.5.4.19
on strongly reflective subcategories. We use a different route, which needs neither these lemmas
nor a small set of morphisms with `P_Σ(C)` as its class of local objects. By HTT Proposition
5.2.7.8 it is enough that every presheaf is the source of a localization morphism, and we find
these morphisms in four steps.

1. Let `c` be the coproduct in `C` of a finite family `c_i`. The map from the coproduct of the
   presheaves represented by the `c_i` to the presheaf represented by `c` is a localization
   morphism.
2. The class of sources of localization morphisms is closed under small sifted colimits, because
   `P_Σ(C)` is (`HigherToposTheory.Chapter5.LocalizationMorphismColimits`).
3. A small coproduct of representable presheaves is the filtered colimit of its finite
   subcoproducts.
4. Every presheaf is the colimit of a simplicial diagram of small coproducts of representable
   presheaves (HTT Lemma 5.5.8.13), and `N(Δ)ᵒᵖ` is sifted (HTT Lemma 5.5.8.4).

Filtered simplicial sets are sifted, so part (5) shows that the localization preserves filtered
colimits. This is the accessibility in part (1). In part (3) the target of the left adjoint can be
any ∞-category.

As in the definition of `P_Σ(C)`, the shapes of diagrams of presheaves lie in the universe `u + 1`
of the presheaves and are degreewise `u`-small.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace ProductPreservingLocalization

open ProductPreservingPresheaves LocalizationMorphismColimits

set_option backward.isDefEq.respectTransparency false

/-! ## Discrete simplicial sets -/

/-- Every simplex is the degenerate simplex on its first vertex. -/
private def IsConstant (Y : SSet.{u}) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (s : Y.obj n),
    Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s) = s

private theorem isConstant_nerve_discrete (T : Type u) : IsConstant (nerve (Discrete T)) := by
  intro n s
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i))))

private theorem isIso_discreteDiagram {Y : SSet.{u}} (hY : IsConstant Y) {T : Type u}
    {X : T → Y _⦋0⦌} (hX : Function.Bijective X) : IsIso (discreteDiagram X) := by
  let f := discreteDiagram X
  have h₀ (v : (nerve (Discrete T)) _⦋0⦌) : f.app (op ⦋0⦌) v = X (v.obj 0).as := by
    have hv : v = (Functor.const _).obj ⟨(v.obj 0).as⟩ :=
      CategoryTheory.Functor.ext (fun i ↦ congrArg v.obj (Subsingleton.elim (α := Fin 1) i 0))
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    conv_lhs => rw [hv]
    exact discreteDiagram_app_zero X _
  have hinj : Function.Injective (f.app (op ⦋0⦌)) := fun v w h ↦ by
    rw [h₀, h₀] at h
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact Discrete.ext (hX.1 h)
  have hnat {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (s : (nerve (Discrete T)).obj n) :
      f.app m ((nerve (Discrete T)).map a s) = Y.map a (f.app n s) :=
    ConcreteCategory.congr_hom (f.naturality a) s
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h ↦ ?_, fun y ↦ ?_⟩
    · rw [← isConstant_nerve_discrete T n s, ← isConstant_nerve_discrete T n t]
      congr 1
      apply hinj
      rw [hnat, hnat]
      exact congrArg _ h
    · obtain ⟨t, ht⟩ := hX.2 (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)
      refine ⟨(nerve (Discrete T)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        ((Functor.const _).obj ⟨t⟩), ?_⟩
      rw [hnat, h₀]
      exact (congrArg _ ht).trans (hY n y)
  exact NatIso.isIso_of_isIso_app f

/-- A discrete simplicial set is the nerve of its set of vertices. -/
private def discreteIso {Y : SSet.{u}} (hY : IsConstant Y) {T : Type u} (e : T ≃ Y _⦋0⦌) :
    nerve (Discrete T) ≅ Y :=
  have := isIso_discreteDiagram hY e.bijective
  asIso (discreteDiagram e)

private theorem IsConstant.subcomplex {Y : SSet.{u}} (hY : IsConstant Y) (A : Y.Subcomplex) :
    IsConstant (A : SSet.{u}) := fun n s ↦ Subtype.ext (hY n s.val)

private theorem IsConstant.lift {Y : SSet.{u}} (hY : IsConstant Y) :
    IsConstant ((SSet.uliftFunctor.{u + 1, u}).obj Y) := fun n s ↦
  ULift.down_injective (hY n s.down)

private theorem IsConstant.hom_ext {Y Z : SSet.{u}} (hY : IsConstant Y) {f g : Y ⟶ Z}
    (h : ∀ y : Y _⦋0⦌, f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) y) : f = g := by
  ext n s
  have hnat (k : Y ⟶ Z) : k.app n s = Z.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (k.app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s)) := by
    refine (congrArg (k.app n) (hY n s)).symm.trans ?_
    exact ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) _
  exact (hnat f).trans ((congrArg _ (h _)).trans (hnat g).symm)

/-- The vertex of the nerve of a set given by an element. -/
private abbrev point {T : Type u} (t : T) : (nerve (Discrete T)) _⦋0⦌ :=
  (Functor.const _).obj ⟨t⟩

private theorem point_eq {T : Type u} (v : (nerve (Discrete T)) _⦋0⦌) : point (v.obj 0).as = v :=
  CategoryTheory.Functor.ext (fun i ↦ congrArg v.obj (Subsingleton.elim (α := Fin 1) 0 i))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-! ## Finite coproducts of representables -/

variable {C : SSet.{u}} [C.Quasicategory]

/-- The universe lift of an ∞-category with finite coproducts has finite coproducts. -/
private theorem exists_isCoproductDiagram_lift
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    {A : Type (u + 1)} [Finite A] (d : nerve (Discrete A) ⟶ U.{u}.obj C) :
    ∃ q : simplicialRightCone (nerve (Discrete A)) ⟶ U.{u}.obj C,
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsCoproductDiagram q := by
  have : Small.{u} A := Countable.toSmall A
  let B := Shrink.{u} A
  have : Finite B := Finite.of_equiv A (equivShrink A)
  let X (b : B) : C _⦋0⦌ := (d.app (op ⦋0⦌) (point ((equivShrink A).symm b))).down
  obtain ⟨c₀, hc₀⟩ := hC B (hasCardinalLT_of_finite _ _ le_rfl) X
  let c := simplicialUndercategoryVertexEquiv _ c₀
  have hc : IsColimitDiagram c.val := (isInfinityColimit_iff_isColimitDiagram _ c₀).1 hc₀
  let v (a : A) : (U.{u}.obj (nerve (Discrete B))) _⦋0⦌ := ULift.up (point (equivShrink A a))
  have hv : Function.Bijective v := by
    refine ⟨fun a b h ↦ (equivShrink A).injective ?_, fun ⟨w⟩ ↦
      ⟨(equivShrink A).symm (w.obj 0).as, ?_⟩⟩
    · exact congrArg (fun w : (U.{u}.obj (nerve (Discrete B))) _⦋0⦌ ↦ (w.down.obj 0).as) h
    · refine congrArg ULift.up ?_
      rw [Equiv.apply_symm_apply]
      exact point_eq w
  let e := discreteIso (isConstant_nerve_discrete B).lift (Equiv.ofBijective v hv)
  refine ⟨simplicialRightConeFunctor.map e.hom ≫ IndAmbient.liftCone.{u, u + 1} c.val, ?_, ?_⟩
  · have hn : simplicialRightConeDiagram.app (nerve (Discrete A)) ≫
        simplicialRightConeFunctor.map e.hom = e.hom ≫ simplicialRightConeDiagram.app _ :=
      (simplicialRightConeDiagram.naturality e.hom).symm
    have hb : simplicialRightConeDiagram.app (U.{u}.obj (nerve (Discrete B))) ≫
        IndAmbient.liftCone.{u, u + 1} c.val = U.{u}.map (discreteDiagram X) :=
      (IndAmbient.liftCone_diagram.{u, u + 1} c.val).trans (congrArg _ c.property)
    refine ((reassoc_of% hn) _).trans ((congrArg (e.hom ≫ ·) hb).trans ?_)
    refine (isConstant_nerve_discrete A).hom_ext fun w ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, point a = w := ⟨_, point_eq w⟩
    have h₁ : e.hom.app (op ⦋0⦌) (point a) = v a := discreteDiagram_app_zero v a
    change (U.{u}.map (discreteDiagram X)).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (point a)) = _
    rw [h₁]
    refine ULift.down_injective ((discreteDiagram_app_zero X _).trans ?_)
    exact congrArg (fun a ↦ (d.app (op ⦋0⦌) (point a)).down) (Equiv.symm_apply_apply _ _)
  · let : (U.{u}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    exact ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff _).2
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c.val).2 hc)

private abbrev P (C : SSet.{u}) := productPreservingPresheafObjects C

omit [C.Quasicategory] in
private theorem admitsSmallColimits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
    (printedPresheaves C) := fun d ↦ (exists_limitAndColimitDiagrams_functorSpaces d).2

/-- A finite coproduct of representable presheaves has a localization. -/
private theorem hasLocalizationMorphism_finiteCoproduct
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {A : Type (u + 1)} [Finite A]
    (d : nerve (Discrete A) ⟶ U.{u}.obj C)
    {t : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C}
    (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app _ ≫ t = d ≫ printedYonedaEmbedding C) :
    HasLocalizationMorphism (P C) (colimitConeApex t) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨q, hq, hcol⟩ := exists_isCoproductDiagram_lift hC d
  refine hasLocalizationMorphism_colimitConeApex_of_cone (s := q ≫ printedYonedaEmbedding C)
    admitsSmallColimits ht (by rw [h, reassoc_of% hq]) (fun z hz ↦ ?_)
    (hasLocalizationMorphism_of_mem admitsSmallColimits ?_)
  · obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z
    exact (isLimitDiagram_presheafCone_iff q F).1
      (isLimitDiagram_presheafCone_comp hcol ((productPreservingPresheafObjects_mk F).1 hz))
  · have ha : colimitConeApex (q ≫ printedYonedaEmbedding C) =
        (printedYonedaEmbedding C).app (op ⦋0⦌) (colimitConeApex q) := SSet.yonedaEquiv_comp _ _
    rw [ha]
    exact productPreservingPresheafObjects_printedYoneda _

/-! ## Small coproducts of representables -/

private theorem small_smallSubcomplex (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    Small.{u} (SmallSubcomplex K Cardinal.aleph0.{u}) := by
  have (n : SimplexCategoryᵒᵖ) : Small.{u} (K.obj n) := inferInstance
  let g (A : SmallSubcomplex K Cardinal.aleph0.{u}) : Set (Σ n : ℕ, K _⦋n⦌) :=
    {x | x.2 ∈ A.1.obj (op ⦋x.1⦌)}
  refine small_of_injective (f := g) fun A B h ↦ Subtype.ext (Subfunctor.ext (funext fun n ↦ ?_))
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  exact Set.ext fun x ↦ (Set.ext_iff.1 h) ⟨n, x⟩

private theorem small_nerve_smallSubcomplex (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K Cardinal.aleph0.{u})) :=
  @small_nerve_of_thin _ _ _ (small_smallSubcomplex K)

private theorem finite_vertices {K : SSet.{u + 1}} (A : SmallSubcomplex K Cardinal.aleph0.{u}) :
    Finite ((A.1 : SSet.{u + 1}) _⦋0⦌) := by
  have hA : Finite (A.1 : SSet.{u + 1}).N := hasCardinalLT_aleph0_iff _ |>.1 A.2
  refine Finite.of_injective
    (fun x ↦ SSet.N.mk (X := (A.1 : SSet.{u + 1})) (n := 0) x (by simp)) fun x y h ↦ ?_
  simpa [SSet.N.ext_iff, SSet.S.ext_iff'] using h

omit [C.Quasicategory] in
/-- A property of all finite coproducts of representables, for a finite discrete simplicial set
as the shape. -/
private theorem of_finiteDiscrete {T : ObjectProperty (printedPresheaves C).HomotopyCategory}
    (hfin : ∀ {A : Type (u + 1)} [Finite A] (d : nerve (Discrete A) ⟶ U.{u}.obj C)
      (t : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C), IsColimitDiagram t →
        simplicialRightConeDiagram.app _ ≫ t = d ≫ printedYonedaEmbedding C →
          T (HomotopyCategory.mk (colimitConeApex t)))
    {Y : SSet.{u + 1}} (hY : IsConstant Y) (hY' : Finite (Y _⦋0⦌)) (d : Y ⟶ U.{u}.obj C)
    {t : simplicialRightCone Y ⟶ printedPresheaves C} (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app Y ≫ t = d ≫ printedYonedaEmbedding C) :
    T (HomotopyCategory.mk (colimitConeApex t)) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let e := discreteIso hY (Equiv.refl _)
  have ha : colimitConeApex (simplicialRightConeFunctor.map e.hom ≫ t) = colimitConeApex t := by
    change (simplicialRightConeFunctor.map e.hom ≫ t).app (op ⦋0⦌) _ = _
    exact congrArg (t.app (op ⦋0⦌)) (simplicialRightConeVertex_map e.hom)
  rw [← ha]
  refine hfin (e.hom ≫ d) _ (((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff t).2 ht) ?_
  have hn : simplicialRightConeDiagram.app (nerve (Discrete (Y _⦋0⦌))) ≫
      simplicialRightConeFunctor.map e.hom = e.hom ≫ simplicialRightConeDiagram.app _ :=
    (simplicialRightConeDiagram.naturality e.hom).symm
  exact ((reassoc_of% hn) t).trans ((congrArg (e.hom ≫ ·) h).trans (Category.assoc _ _ _).symm)

omit [C.Quasicategory] in
/-- A small coproduct of representable presheaves is the colimit of a small filtered diagram whose
values are finite coproducts of representable presheaves, namely its finite subcoproducts. -/
theorem exists_filteredColimit_of_smallCoproduct_printedYoneda {I : Type (u + 1)} [Small.{u} I]
    (a : nerve (Discrete I) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    {t : simplicialRightCone (nerve (Discrete I)) ⟶ printedPresheaves C}
    (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app _ ≫ t = a ≫ printedYonedaEmbedding C) :
    ∃ (K : SSet.{u + 1}) (b : simplicialRightCone K ⟶ printedPresheaves C),
      FunctorToTypes.Small.{u} K ∧ IsKappaFiltered K Cardinal.aleph0.{u} ∧ IsColimitDiagram b ∧
        colimitConeApex b = colimitConeApex t ∧
          ∀ k, ∃ (A : Type (u + 1)) (_ : Finite A) (d : nerve (Discrete A) ⟶
            (SSet.uliftFunctor.{u + 1, u}).obj C)
            (s : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C),
              IsColimitDiagram s ∧
                simplicialRightConeDiagram.app _ ≫ s = d ≫ printedYonedaEmbedding C ∧
                  (simplicialRightConeDiagram.app K ≫ b).app (op ⦋0⦌) k = colimitConeApex s := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let K := nerve (Discrete I)
  let p := a ≫ printedYonedaEmbedding C
  have hK : FunctorToTypes.Small.{u} K := @small_nerve_of_thin (Discrete I) _ _
    (small_of_injective (f := Discrete.as) fun _ _ h ↦ Discrete.ext h)
  have hτ : Cardinal.aleph0.{u}.IsRegular := Cardinal.isRegular_aleph0
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily K Cardinal.aleph0.{u})
  let N := nerve (SmallSubcomplex K Cardinal.aleph0.{u})
  have hN : FunctorToTypes.Small.{u} N := small_nerve_smallSubcomplex K
  have hstage (A : SmallSubcomplex K Cardinal.aleph0.{u}) :
      ∃ q : simplicialRightCone (F.obj A).left ⟶ printedPresheaves C,
        simplicialRightConeDiagram.app _ ≫ q = (F.obj A).hom ≫ p ∧ IsColimitDiagram q := by
    have : FunctorToTypes.Small.{u} (F.obj A).left := fun n ↦
      small_of_injective (f := fun x : (A.1 : SSet.{u + 1}).obj n ↦ x.1) Subtype.val_injective
    exact admitsSmallColimits _
  choose q hq hcol using hstage
  obtain ⟨r, hr, hrq⟩ := DiagramDecomposition.exists_decomposition_extension F p q hq hcol
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hτ
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨t, h⟩
  have hc : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact ht
  obtain ⟨b, hb, hbc⟩ := (DiagramDecomposition.exists_colimit_at_iff F p r hr
    (fun A ↦ hrq A ▸ hcol A) (DiagramDecomposition.isRightAnodyne_nerveInclusion F hnd hdeg) _).1
      ⟨c, rfl, (isInfinityColimit_iff_isHInitial p c).1 hc⟩
  have hbc' := (isInfinityColimit_iff_isColimitDiagram _ b).1
    ((isInfinityColimit_iff_isHInitial _ b).2 hbc)
  have hapex : colimitConeApex (simplicialUndercategoryVertexEquiv _ b).val =
      colimitConeApex t := by
    have h₁ := vertex_apex _ b
    have h₂ := vertex_apex p c
    rw [show (simplicialUndercategoryVertexEquiv p c).val = t from
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)] at h₂
    exact h₁.trans (hb.trans h₂.symm)
  refine ⟨N, _, hN, SmallSubcomplex.isKappaFiltered_nerve (K := K) hτ, hbc', hapex, fun k ↦ ?_⟩
  have hbase := (simplicialUndercategoryVertexEquiv _ b).property
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective k
  have hv : (simplicialRightConeDiagram.app N ≫
      (simplicialUndercategoryVertexEquiv _ b).val).app (op ⦋0⦌) (nerveEquiv.symm A) =
        colimitConeApex (q A) := by
    refine (congrArg (fun f : N ⟶ printedPresheaves C ↦ f.app (op ⦋0⦌) (nerveEquiv.symm A))
      hbase).trans ?_
    change r.app (op ⦋0⦌) (DiagramDecomposition.vertex F A) = _
    rw [← DiagramDecomposition.coneMap_vertex F A, ← hrq A]
    exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app _)
      (DiagramDecomposition.coneMap F A ≫ r)).symm
  rw [hv]
  exact of_finiteDiscrete (T := fun x ↦ ∃ (A : Type (u + 1)) (_ : Finite A)
    (d : nerve (Discrete A) ⟶ U.{u}.obj C)
    (s : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C), IsColimitDiagram s ∧
      simplicialRightConeDiagram.app _ ≫ s = d ≫ printedYonedaEmbedding C ∧
        HomotopyCategory.objEquiv x = colimitConeApex s)
    (fun d s hs h ↦ ⟨_, inferInstance, d, s, hs, h, rfl⟩)
    ((isConstant_nerve_discrete I).subcomplex A.1) (finite_vertices A)
    ((F.obj A).hom ≫ a) (hcol A) ((hq A).trans (Category.assoc _ _ _).symm)

omit [C.Quasicategory] in
/-- **Induction for small coproducts of representables.** A property of presheaves holds for all
small coproducts of representable presheaves if it holds for the finite ones and is closed under
small filtered colimits. A small coproduct is the filtered colimit of its finite subcoproducts. -/
theorem of_smallCoproduct_printedYoneda
    {T : ObjectProperty (printedPresheaves C).HomotopyCategory}
    (hfilt : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K Cardinal.aleph0.{u} → ∀ q : simplicialRightCone K ⟶ printedPresheaves C,
        IsColimitDiagram q → (∀ k, T (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
            T (HomotopyCategory.mk (colimitConeApex q)))
    (hfin : ∀ {A : Type (u + 1)} [Finite A] (d : nerve (Discrete A) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C)
      (t : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C), IsColimitDiagram t →
        simplicialRightConeDiagram.app _ ≫ t = d ≫ printedYonedaEmbedding C →
          T (HomotopyCategory.mk (colimitConeApex t)))
    {I : Type (u + 1)} [Small.{u} I]
    (a : nerve (Discrete I) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    {t : simplicialRightCone (nerve (Discrete I)) ⟶ printedPresheaves C}
    (ht : IsColimitDiagram t)
    (h : simplicialRightConeDiagram.app _ ≫ t = a ≫ printedYonedaEmbedding C) :
    T (HomotopyCategory.mk (colimitConeApex t)) := by
  obtain ⟨K, b, _, hK, hb, hbt, hv⟩ :=
    exists_filteredColimit_of_smallCoproduct_printedYoneda a ht h
  rw [← hbt]
  refine hfilt hK b hb fun k ↦ ?_
  obtain ⟨A, _, d, s, hs, hsd, hk⟩ := hv k
  rw [hk]
  exact hfin d s hs hsd

/-! ## All presheaves -/

/-- The shape `N(Δ)ᵒᵖ` of geometric realizations is degreewise small. -/
theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{u + 1} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{u + 1} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down
      invFun := fun G ↦ G ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

private theorem exists_degreeVertex_eq (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    ∃ n, PresheafSimplicialResolution.degreeVertex n = k := by
  let v := PresheafSimplicialResolution.indexIso.hom.app (op ⦋0⦌) k
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective v
  refine ⟨(AsSmall.down.obj x).unop.len, ?_⟩
  change PresheafSimplicialResolution.indexIso.inv.app (op ⦋0⦌) (nerveEquiv.symm x) = k
  rw [hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    PresheafSimplicialResolution.indexIso.hom_inv_id (op ⦋0⦌)) k

omit [C.Quasicategory] in
/-- **Induction for presheaves.** A property holds for all presheaves on `C` if it holds for the
finite coproducts of representable presheaves and is closed under small filtered colimits and
geometric realizations. By HTT Lemma 5.5.8.13 every presheaf is the colimit of a simplicial
diagram of small coproducts of representable presheaves. -/
theorem of_printedPresheaf {T : ObjectProperty (printedPresheaves C).HomotopyCategory}
    (hfilt : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K Cardinal.aleph0.{u} → ∀ q : simplicialRightCone K ⟶ printedPresheaves C,
        IsColimitDiagram q → (∀ k, T (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
            T (HomotopyCategory.mk (colimitConeApex q)))
    (hreal : ∀ q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves C,
      IsColimitDiagram q → (∀ k, T (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k))) →
          T (HomotopyCategory.mk (colimitConeApex q)))
    (hfin : ∀ {A : Type (u + 1)} [Finite A] (d : nerve (Discrete A) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C)
      (t : simplicialRightCone (nerve (Discrete A)) ⟶ printedPresheaves C), IsColimitDiagram t →
        simplicialRightConeDiagram.app _ ≫ t = d ≫ printedYonedaEmbedding C →
          T (HomotopyCategory.mk (colimitConeApex t)))
    (x : (printedPresheaves C) _⦋0⦌) : T (HomotopyCategory.mk x) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨R⟩ := PresheafSimplicialResolution.exists_printedPresheaf_simplicialResolution C x
  have hapex : colimitConeApex R.cone = x :=
    (congrArg SSet.yonedaEquiv R.apex).trans (SSet.yonedaEquiv_const _)
  rw [← hapex]
  refine hreal _ R.isColimit fun k ↦ ?_
  obtain ⟨n, rfl⟩ := exists_degreeVertex_eq k
  obtain ⟨I, _, a, c, hc, hx, hcol⟩ := R.degreeCoproduct n
  have hv := (congrArg SSet.yonedaEquiv hx).trans (SSet.yonedaEquiv_const _)
  rw [← hv]
  exact of_smallCoproduct_printedYoneda hfilt hfin a hcol hc

/-- Every presheaf has a localization. -/
private theorem hasLocalizationMorphism (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    (x : (printedPresheaves C) _⦋0⦌) : HasLocalizationMorphism (P C) x := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have hΔ : IsSifted (simplexCategoryNerve.{u + 1}).op := isSifted_op_nerve_asSmall_simplexCategory
  have := small_simplexCategoryNerve_op.{u}
  exact of_printedPresheaf
    (T := fun x ↦ HasLocalizationMorphism (P C) (HomotopyCategory.objEquiv x))
    (fun hK _ hq h ↦ hasLocalizationMorphism_colimitConeApex admitsSmallColimits
      (fun _ hq hP ↦ productPreservingPresheafObjects_colimitConeApex hK.isSifted.1 hK.isSifted.2
        hq hP) hq h)
    (fun _ hq h ↦ hasLocalizationMorphism_colimitConeApex admitsSmallColimits
      (fun _ hq hP ↦ productPreservingPresheafObjects_colimitConeApex hΔ.1 hΔ.2 hq hP) hq h)
    (fun d _ ht h ↦ hasLocalizationMorphism_finiteCoproduct hC d ht h) x

end ProductPreservingLocalization

open ProductPreservingLocalization LocalizationMorphismColimits ProductPreservingPresheaves

variable {C : SSet.{u}} [C.Quasicategory]

/-- The presheaves which preserve finite products form a reflective subcategory of the
presheaves on `C`, if `C` has finite coproducts. -/
theorem isReflectiveSubcategory_productPreservingPresheafObjects
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) :
    IsReflectiveSubcategory (productPreservingPresheafObjects C) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  exact isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism _
    (hasLocalizationMorphism hC)

/-- The inclusion of `P_Σ(C)` into the presheaves on `C` preserves small sifted colimits. This is
a form of HTT Proposition 5.5.8.10 (4). -/
theorem isColimitDiagram_productPreservingPresheaves_ι {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hK : IsSifted K)
    {q : simplicialRightCone K ⟶ (productPreservingPresheaves C : SSet.{u + 1})}
    (hq : IsColimitDiagram q) : IsColimitDiagram (q ≫ (productPreservingPresheaves C).ι) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  exact isColimitDiagram_fullSubcategory_ι
    (fun q hq hP ↦ productPreservingPresheafObjects_colimitConeApex hK.1 hK.2 hq hP) hq
    (admitsSmallColimits (K := K) _)

/-- HTT Proposition 5.5.8.10 (5). A left adjoint `L` of the inclusion of `P_Σ(C)` preserves small
sifted colimits, when it is regarded as a functor from the presheaves on `C` to themselves. -/
theorem isColimitDiagram_comp_productPreservingReflector
    {L : printedPresheaves C ⟶ (productPreservingPresheaves C : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (productPreservingPresheaves C).ι) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hK : IsSifted K)
    {q : simplicialRightCone K ⟶ printedPresheaves C} (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ L ≫ (productPreservingPresheaves C).ι) := by
  exact (congrArg (fun f : simplicialRightCone K ⟶ printedPresheaves C ↦ IsColimitDiagram f)
    (Category.assoc _ _ _)).mp
      (isColimitDiagram_productPreservingPresheaves_ι hK (hL.isColimitDiagram_comp q hq))

/-- HTT Proposition 5.5.8.10 (1). Let `C` be a small ∞-category with finite coproducts. Then
`P_Σ(C)` is an accessible localization of the presheaves on `C`: the inclusion has a left adjoint
`L`, and `L`, regarded as an endofunctor of the presheaves, preserves small filtered colimits. -/
theorem exists_accessibleLocalization_productPreservingPresheaves
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) :
    ∃ L : printedPresheaves C ⟶ (productPreservingPresheaves C : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (productPreservingPresheaves C).ι ∧
        IsKappaContinuousOfSize (L ≫ (productPreservingPresheaves C).ι) Cardinal.aleph0.{u} := by
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hC
  have hP : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  exact ⟨L, hL, hP, hP, Cardinal.isRegular_aleph0, fun _ d ↦ admitsSmallColimits d,
    fun hK _ hq ↦ isColimitDiagram_comp_productPreservingReflector hL hK.isSifted hq⟩

omit [C.Quasicategory] in
/-- HTT Proposition 5.5.8.10 (3). Let `F` be left adjoint to `G`, where `F` is defined on the
presheaves on `C`. Then `G` factors through `P_Σ(C)` exactly when the composite of `F` with the
Yoneda embedding preserves finite coproducts. HTT assumes that the target `D` of `F` is
presentable; here it can be any ∞-category. -/
theorem range_le_productPreservingPresheaves_iff {D : SSet.{u + 1}} [D.Quasicategory]
    {F : printedPresheaves C ⟶ D} {G : D ⟶ printedPresheaves C}
    (hF : IsQuasicategoryLeftAdjoint F G) :
    Subcomplex.range G ≤ productPreservingPresheaves C ↔
      ∀ (A : Type (u + 1)) [Finite A]
        (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj C), IsCoproductDiagram q →
          IsCoproductDiagram (q ≫ printedYonedaEmbedding C ≫ F) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have key (A : Type (u + 1)) [Finite A]
      (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C) (d : D _⦋0⦌) :
      IsLimitDiagram (presheafCone q ≫
          (functionSpaceVertexEquiv _ _).symm (G.app (op ⦋0⦌) d)) ↔
        simplicialGeometricWeakEquivalences (sectionSpaceRestriction
          (simplicialJoinInl (nerve (Discrete A)) Δ[0]) (overProjection d)
            (q ≫ printedYonedaEmbedding C ≫ F)) := by
    have : FunctorToTypes.Small.{u} (nerve (Discrete A)) :=
      @small_nerve_of_thin (Discrete A) _ _ (Countable.toSmall _)
    obtain ⟨t, ht, htc⟩ := admitsSmallColimits (C := C) (K := nerve (Discrete A))
      (simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ q ≫ printedYonedaEmbedding C)
    rw [isLimitDiagram_presheafCone_iff, Equiv.apply_symm_apply]
    refine (sectionSpaceRestriction_map_iff_of_leftAdjoint hF htc ht d).trans ?_
    exact Iff.of_eq (congrArg (fun f : simplicialRightCone (nerve (Discrete A)) ⟶ D ↦
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction
        (simplicialJoinInl (nerve (Discrete A)) Δ[0]) (overProjection d) f))
          (Category.assoc _ _ _))
  have hmem (d : D _⦋0⦌) : productPreservingPresheafObjects C (HomotopyCategory.mk
      (G.app (op ⦋0⦌) d)) ↔ ∀ (A : Type (u + 1)) [Finite A]
        (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C),
          IsCoproductDiagram q → simplicialGeometricWeakEquivalences (sectionSpaceRestriction
            (simplicialJoinInl (nerve (Discrete A)) Δ[0]) (overProjection d)
              (q ≫ printedYonedaEmbedding C ≫ F)) := by
    refine (preservesFiniteProductCones_iff _).trans ?_
    exact forall₄_congr fun A _ q _ ↦ key A q d
  refine ⟨fun h A _ q hq ↦ (isColimitDiagram_iff_test _).2 fun d ↦ ?_, fun h ↦ ?_⟩
  · exact (hmem d).1 ((mem_fullSubcategory_obj_zero _ _).1 (h _ ⟨d, rfl⟩)) A q hq
  · refine range_le_fullSubcategory_of_vertices _ G fun d ↦ (hmem d).2 fun A _ q hq ↦ ?_
    exact (isColimitDiagram_iff_test _).1 (h A q hq) d

end

end HigherToposTheory
