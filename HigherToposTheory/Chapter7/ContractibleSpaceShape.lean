module

public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval

import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.StrictSheafMorphisms
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

/-!
# Contractible spaces have trivial shape

Let `X` be a locally compact Hausdorff space of finite covering dimension whose open subsets are
paracompact. We show that `X` has trivial shape if `X` is contractible and has a basis of
contractible open subsets. In other words, `K ⟶ Γ(X, K)` is an equivalence for every space `K`,
where the target is the space of global sections of the constant sheaf.

* `hasTrivialSheafShape_of_contractibleSpace`: the statement above.
* `hasTrivialSheafShape_of_convex`: locally compact convex subsets of finite covering dimension of a
  normed space have trivial shape.
* `hasTrivialSheafShape_unitInterval`: the unit interval has trivial shape.

## Proof

Let `T` be a topological space. By [HTT Proposition
7.1.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715) the simplicial presheaf
`V ↦ Sing Map(V, T)` is a sheaf `G` on `X`. Let `x` be a point of `X`. Restriction to `x` is a
morphism `e` from `G` to the direct image of the corresponding sheaf on a point, and `e` is an
equivalence on the sections over contractible neighbourhoods of `x`. So `e` is an equivalence on
global sections and on stalks at `x`. It follows formally that the counit `c(Γ(G)) ⟶ G` is an
equivalence on stalks at `x`, where `c` is the constant sheaf functor
(`isIso_map_counit_app`). Since the dimension is finite, the counit is an equivalence, and hence so
is the unit at `Γ(G)`. For `T = |K|` the space `Γ(G)` is equivalent to `K`.

The basis of contractible open subsets is used to compute the stalks of `G`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse simplicialHomotopyOfCylinder
  isIso_toKanHomotopyCategory_map_iff_of_kan   exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.FunctorFilteredColimits
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace HigherToposTheory

noncomputable section

/-! ### Counits and conservative families -/

section Categories

variable {S : Type u₁} [Category.{v₁} S] {M : Type u₂} [Category.{v₂} M] {P : Type u₃}
  [Category.{v₃} P]

/-- Let `c ⊣ Γ` and `T ⊣ R` be adjunctions, where `T` can be composed with `c`. Let `e : G ⟶ R(A)`
be a morphism which `Γ` and `T` send to isomorphisms. If the counits of `T ⊣ R` and of the composite
adjunction are isomorphisms at `A`, then `T` sends the counit `c(Γ(G)) ⟶ G` to an isomorphism. -/
private theorem isIso_map_counit_app {c : S ⥤ M} {Γ : M ⥤ S} {T : M ⥤ P} {R : P ⥤ M} (adj : c ⊣ Γ)
    (adj' : T ⊣ R) {G : M} {A : P} (e : G ⟶ R.obj A) [IsIso (Γ.map e)] [IsIso (T.map e)]
    [IsIso (adj'.counit.app A)] [IsIso ((adj.comp adj').counit.app A)] :
    IsIso (T.map (adj.counit.app G)) := by
  have h₁ : T.map (adj.counit.app (R.obj A)) ≫ adj'.counit.app A =
      (adj.comp adj').counit.app A := by simp
  have : IsIso (T.map (adj.counit.app (R.obj A)) ≫ adj'.counit.app A) := h₁ ▸ inferInstance
  have h₂ : IsIso (T.map (adj.counit.app (R.obj A))) := IsIso.of_isIso_comp_right _
    (adj'.counit.app A)
  have h₃ : T.map (adj.counit.app G) ≫ T.map e =
      T.map (c.map (Γ.map e)) ≫ T.map (adj.counit.app (R.obj A)) := by
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (adj.counit_naturality e).symm
  have : IsIso (T.map (adj.counit.app G) ≫ T.map e) := h₃ ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (T.map e)

end Categories

/-! ### The singular complexes of mapping spaces -/

section Singular

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W] (T : Type u) [TopologicalSpace T]

/-- The projection `X × T ⟶ X`. -/
private abbrev productOver (X : Type u) [TopologicalSpace X] : Over (TopCat.of X) :=
  Over.mk (TopCat.ofHom (ContinuousMap.fst : C(X × T, X)))

/-- The simplicial presheaf on `X` whose `n`-simplices on `V` are the maps `V × |Δⁿ| ⟶ T`, written
as sections of the projection `X × T ⟶ X`. -/
private abbrev singularPresheaf (X : Type u) [TopologicalSpace X] : (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  relativeSingularPresheaf (productOver T X)

private theorem singularPresheaf_kan (V : (Opens X)ᵒᵖ) :
    ((singularPresheaf T X).obj V).KanComplex :=
  relativeSingularSet_kanComplex _ _

private theorem isSheaf_singularPresheaf [T2Space X] [∀ U : Opens X, ParacompactSpace U] :
    IsSheaf (strictPresheafDiagramOfSpace (singularPresheaf T X) (singularPresheaf_kan T)) := by
  let B : Set (Opens (TopCat.of X)) := Set.univ
  let φ : Opens (ULift.{u + 1} X) ≃o B :=
    (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.trans OrderIso.Set.univ.symm
  have hk (V) : ((relativeSingularBasisPresheaf B (productOver T X)).obj V).KanComplex :=
    relativeSingularSet_kanComplex _ _
  have h : strictPresheafDiagram φ (relativeSingularBasisPresheaf B (productOver T X)) hk =
      strictPresheafDiagramOfSpace (singularPresheaf T X) (singularPresheaf_kan T) := by
    refine (congrArg (_ ≫ ·) (strictKanDiagramNerve_restrict (RelativeRealization.inclusion B).op
      (singularPresheaf T X) (singularPresheaf_kan T)).symm).trans ?_
    rfl
  have hb : IsTopologicalBasis (Set.range fun V : B ↦ (V.1 : Set (TopCat.of X))) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦
      ⟨U, ⟨⟨⟨U, hU⟩, trivial⟩, rfl⟩, hx, subset_rfl⟩
    rintro _ ⟨V, rfl⟩
    exact V.1.isOpen
  have : T2Space (TopCat.of X) := ‹T2Space X›
  have hs := isSimplicialPresheafSheaf_relativeSingular (B := B) hb (fun _ ↦ trivial)
    (fun V ↦ (inferInstance : ∀ U : Opens X, ParacompactSpace U) V.1) (productOver T X)
  intro U S hS
  rw [← h]
  refine (isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone φ _ _ hk).1 hs U S hS.1 hS.2.1 ?_
  intro x
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 (show ULift.up x.1 ∈ U from x.2))
  exact ⟨φ V, show φ.symm (φ V) ∈ S from (φ.symm_apply_apply V).symm ▸ hV, hxV⟩

variable {T}

/-- Precomposition with a map `g : V' ⟶ V`. -/
private def singularPrecomp {V : Opens X} {V' : Opens W} (g : C(V', V)) :
    relativeSingularSet (productOver T X) V ⟶ relativeSingularSet (productOver T W) V' where
  app n := ↾fun s ↦ ⟨⟨fun z ↦ ((z.1 : W), (s.val (g z.1, z.2)).2), by fun_prop⟩, fun _ ↦ rfl⟩
  naturality _ _ _ := rfl

private theorem singularPrecomp_val {V : Opens X} {V' : Opens W} (g : C(V', V)) {n}
    (s : (relativeSingularSet (productOver T X) V).obj n) (z) :
    ((singularPrecomp g).app n s).val z = ((z.1 : W), (s.val (g z.1, z.2)).2) := rfl

/-- Homotopic maps have homotopic precompositions. -/
private def singularPrecompHomotopy {V : Opens X} {V' : Opens W} {g g' : C(V', V)}
    (H : g.Homotopy g') : SSet.Homotopy (singularPrecomp (T := T) g) (singularPrecomp g') :=
  simplicialHomotopyOfCylinder
    { app n := ↾fun a ↦ ⟨⟨fun z ↦ ((z.1 : W), (a.1.val (H (parameter a.2 z.2, z.1), z.2)).2),
        by fun_prop⟩, fun _ ↦ rfl⟩
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, c⟩
        apply Subtype.ext
        ext z
        refine Prod.ext rfl ?_
        change (a.val (H (parameter ((Δ[1] : SSet.{u}).map f c) z.2, z.1), z.2.map f.unop)).2 =
          (a.val (H (parameter c (z.2.map f.unop), z.1), z.2.map f.unop)).2
        have h := parameter_map f.unop c z.2
        rw [Quiver.Hom.op_unop] at h
        rw [h]
        rfl }
    (by
      ext n a
      apply Subtype.ext
      ext z
      refine Prod.ext rfl ?_
      change (a.val (H (parameter (SSet.ι₀.app n a).2 z.2, z.1), z.2)).2 = _
      rw [parameter_zero, H.apply_zero]
      rfl)
    (by
      ext n a
      apply Subtype.ext
      ext z
      refine Prod.ext rfl ?_
      change (a.val (H (parameter (SSet.ι₁.app n a).2 z.2, z.1), z.2)).2 = _
      rw [parameter_one, H.apply_one]
      rfl)

private theorem singularPrecomp_id (V : Opens X) :
    singularPrecomp (T := T) (ContinuousMap.id V) = 𝟙 _ := by
  ext n s
  apply Subtype.ext
  ext z
  exact Prod.ext (s.property z).symm rfl

private theorem hasSimplicialHomotopyInverse_singularPrecomp {V : Opens X} {V' : Opens W}
    [ContractibleSpace V] [ContractibleSpace V'] (g : C(V', V)) :
    HasSimplicialHomotopyInverse (singularPrecomp (T := T) g) := by
  have key {Z : Type u} [TopologicalSpace Z] [ContractibleSpace Z] (a : C(Z, Z)) :
      a.Homotopic (.id Z) := by
    obtain ⟨p, hp⟩ := id_nullhomotopic Z
    have h₁ : a.Homotopic (.const Z (a p)) := by
      simpa using (ContinuousMap.Homotopic.refl a).comp hp
    refine h₁.trans (.trans ?_ hp.symm)
    have : Nonempty Z := ⟨p⟩
    exact ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined _ _)
  obtain ⟨v'⟩ := (inferInstance : Nonempty V')
  let r : C(V, V') := .const _ v'
  obtain ⟨H⟩ := key (g.comp r)
  obtain ⟨H'⟩ := key (r.comp g)
  exact ⟨singularPrecomp r,
    ⟨singularPrecomp_id (T := T) V ▸ singularPrecompHomotopy H⟩,
    ⟨singularPrecomp_id (T := T) V' ▸ singularPrecompHomotopy H'⟩⟩

/-! ### Evaluation at a point -/

private theorem sheafOfDiagram_eq_sheafDirectImage {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (p : C(X, Y)) {C : SSet.{u}} [C.Quasicategory]
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) {F' : nerve (Opens Y)ᵒᵖ ⟶ C} (hF' : IsSheaf F')
    (h : F' = nerveMap (preimageOpens p).monotone.functor.op ≫ F) :
    sheafOfDiagram F' hF' = (sheafDirectImage p C).app (op ⦋0⦌) (sheafOfDiagram F hF) := by
  subst h
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (sheafDirectImage_ι p C) (op ⦋0⦌))
    (sheafOfDiagram F hF)
  have h₂ := functionSpaceVertexEquiv_pre (nerveMap (preimageOpens p).monotone.functor.op) F
  exact Subtype.ext (h₂.symm.trans h₁.symm)

variable (T)

/-- The object of `Shv(X)` with sections `V ↦ Sing Map(V, T)`. -/
private def singularSheaf (X : Type u) [TopologicalSpace X] [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram _ (isSheaf_singularPresheaf T (X := X))

/-- The simplicial presheaf `V ↦ Sing Map(j⁻¹ V, T)`. -/
private abbrev singularPresheafPreimage (j : C(W, X)) : (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  (preimageOpens j).monotone.functor.op ⋙ singularPresheaf T W

/-- The map from `j⁻¹ V` to `V`. -/
private def preimageMap (j : C(W, X)) (V : Opens X) : C(preimageOpens j V, V) :=
  ⟨fun w ↦ ⟨j w, w.2⟩, by fun_prop⟩

private def singularPresheafMap (j : C(W, X)) :
    singularPresheaf T X ⟶ singularPresheafPreimage T j where
  app V := singularPrecomp (preimageMap j V.unop)
  naturality _ _ _ := rfl

variable [T2Space X] [∀ U : Opens X, ParacompactSpace U] [T2Space W]
  [∀ U : Opens W, ParacompactSpace U]

/-- Precomposition with `j` as a morphism of `Shv(X)`. -/
private theorem exists_edge_singularSheaf (j : C(W, X)) :
    ∃ f : Edge (singularSheaf T X)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} j) spaces.{u}).app (op ⦋0⦌)
          (singularSheaf T W)),
      ∀ V : Opens (ULift.{u + 1} X),
        ContractibleSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) →
        ContractibleSpace (preimageOpens j ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V)) →
        IsIso (homMk (sheafValueMap f V)) := by
  have hk (V) : ((singularPresheafPreimage T j).obj V).KanComplex := singularPresheaf_kan T _
  have h : strictPresheafDiagramOfSpace (singularPresheafPreimage T j) hk =
      nerveMap (preimageOpens (uliftContinuousMap.{u, u + 1} j)).monotone.functor.op ≫
        strictPresheafDiagramOfSpace (singularPresheaf T W) (singularPresheaf_kan T) := by
    refine (congrArg (_ ≫ ·) (strictKanDiagramNerve_restrict
      (preimageOpens j).monotone.functor.op (singularPresheaf T W)
      (singularPresheaf_kan T)).symm).trans ?_
    rfl
  have hs : IsSheaf (strictPresheafDiagramOfSpace (singularPresheafPreimage T j) hk) :=
    h ▸ isSheaf_comp_preimageOpens _ (isSheaf_singularPresheaf T)
  obtain ⟨f, hf⟩ := exists_edge_sheafOfDiagram_of_natTrans (singularPresheaf_kan T) hk
    (isSheaf_singularPresheaf T) hs (singularPresheafMap T j)
  have h' : sheafOfDiagram _ hs = (sheafDirectImage (uliftContinuousMap.{u, u + 1} j)
      spaces.{u}).app (op ⦋0⦌) (singularSheaf T W) :=
    sheafOfDiagram_eq_sheafDirectImage _ (isSheaf_singularPresheaf T) hs h
  rw [← h']
  refine ⟨f, fun V h₁ h₂ ↦ hf V ?_⟩
  exact hasSimplicialHomotopyInverse_singularPrecomp (V' := preimageOpens j _) (preimageMap j _)

end Singular

/-! ### Contractible spaces -/

section Contractible

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [∀ U : Opens X, ParacompactSpace U]

private theorem contractibleSpace_opens_punit {U : Opens PUnit.{u + 1}} (h : PUnit.unit ∈ U) :
    ContractibleSpace U :=
  (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, h⟩, .refl _⟩

variable (T : Type u) [TopologicalSpace T]

/-- The canonical map from the constant sheaf to the singular sheaf is an equivalence. -/
private theorem isIso_counit_singularSheaf {n : ℕ} (hX : HasCoveringDimLE X n) [ContractibleSpace X]
    (hB : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V ≤ U, x ∈ V ∧ ContractibleSpace V)
    (adj : mapHomotopyCategory (constantSheafFunctor (ULift.{u + 1} X)) ⊣
      mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})) :
    IsIso (adj.counit.app (HomotopyCategory.mk (singularSheaf T X))) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  have : ParacompactSpace X :=
    (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace (Y := (⊤ : Opens X))
  obtain ⟨ε, hε⟩ := exists_edge_of_homotopyCategory_hom
    (adj.counit.app (HomotopyCategory.mk (singularSheaf T X)))
  rw [← hε]
  refine hX.isIso_homMk_iff_forall_isStalkEquivalence.2 fun ⟨x⟩ ↦ ?_
  let j : C(PUnit.{u + 1}, X) := ⟨fun _ ↦ x, continuous_const⟩
  let i := uliftContinuousMap.{u, u + 1} j
  refine (isIso_map_sheafPullback_iff_isStalkEquivalence i ε ⟨PUnit.unit⟩).1 ?_
  obtain ⟨f, hf⟩ := exists_edge_singularSheaf T j
  have hf' (V : Opens (ULift.{u + 1} X)) (hx : x ∈ φ V) (hV : ContractibleSpace (φ V)) :
      IsIso (homMk (sheafValueMap f V)) := hf V hV (contractibleSpace_opens_punit hx)
  have hΓ : IsIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).map
      (homMk f)) := by
    have : ContractibleSpace (φ ⊤) :=
      (Homeomorph.Set.univ X).contractibleSpace_iff.2 inferInstance
    exact isIso_homMk_of_edge_eq (sheafValueMap f ⊤)
      (f.map (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})) rfl (hf' ⊤ trivial this)
  have hT : IsIso ((mapHomotopyCategory (sheafPullback i)).map (homMk f)) := by
    refine (isIso_map_sheafPullback_iff_isStalkEquivalence i f ⟨PUnit.unit⟩).2
      (isStalkEquivalence_of_forall_exists fun V hV ↦ ?_)
    obtain ⟨V', hle, hx, hV'⟩ := hB x (φ V) hV
    have e : φ (φ.symm V') = V' := φ.apply_symm_apply V'
    exact ⟨φ.symm V', φ.symm_apply_le.2 hle, show x ∈ φ (φ.symm V') from e.symm ▸ hx,
      hf' _ (e.symm ▸ hx) (e.symm ▸ hV')⟩
  obtain ⟨adj'⟩ := (sheafPullback_isLeftAdjoint i).nonempty_adjunction
  let R := mapHomotopyCategory (sheafDirectImage i spaces.{u})
  -- The counit of `i^* ⊣ i_*` is an isomorphism.
  have hi : IsClosedEmbedding i :=
    i.continuous.isClosedEmbedding (Function.injective_of_subsingleton i)
  have h₁ : AreHomotopic (sheafDirectImage i spaces.{u} ≫ sheafPullback i) (𝟙 _) :=
    (((sheafPullback_isLeftAdjoint i).areHomotopic_leftAdjoint
      (sheafInverseImage_isLeftAdjoint.{u + 1, u} hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces hi)).comp_left _).trans
      (areHomotopic_sheafDirectImage_sheafInverseImage hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces hi)
  obtain ⟨e₁⟩ := h₁.nonempty_mapHomotopyCategory_iso
  have := adj'.isIso_counit_of_iso
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ e₁ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
  -- The composite right adjoint is an equivalence, the global sections of sheaves on a point.
  let e₂ : mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}) ≅
      R ⋙ mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) :=
    eqToIso ((congrArg mapHomotopyCategory (sheafDirectImage_sheafGlobalSections i _)).symm.trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (isCategoricalEquivalence_sheafGlobalSections (X := ULift.{u + 1} PUnit.{u + 1}))).1.ordinary
  have := (ff.ofIso e₂).full
  have := (ff.ofIso e₂).faithful
  let e : HomotopyCategory.mk (singularSheaf T X) ⟶
    R.obj (HomotopyCategory.mk (singularSheaf T PUnit.{u + 1})) := homMk f
  have : IsIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).map e) :=
    hΓ
  have : IsIso ((mapHomotopyCategory (sheafPullback i)).map e) := hT
  have h₂ := isIso_map_counit_app adj adj' e
  rw [← hε] at h₂
  exact h₂

/-- The simplicial presheaf of the space `PUnit` has the value `Sing T` on the whole space. -/
private def singularPresheafPUnitIso : TopCat.toSSet.obj (TopCat.of T) ≅
    relativeSingularSet (productOver T PUnit.{u + 1}) ⊤ :=
  NatIso.ofComponents
    (fun n ↦ Equiv.toIso
      { toFun s := ⟨⟨fun z ↦ (PUnit.unit, TopCat.toSSetObjEquiv _ n s z.2), by fun_prop⟩,
          fun _ ↦ rfl⟩
        invFun s := (TopCat.toSSetObjEquiv _ n).symm
          ((ContinuousMap.snd : C(PUnit.{u + 1} × T, T)).comp
            (s.val.comp ⟨fun t ↦ (⟨PUnit.unit, trivial⟩, t), by fun_prop⟩))
        left_inv s := (TopCat.toSSetObjEquiv _ n).injective (by
          rw [Equiv.apply_symm_apply]
          rfl)
        right_inv s := by
          apply Subtype.ext
          ext z
          refine Prod.ext rfl ?_
          change (TopCat.toSSetObjEquiv _ n ((TopCat.toSSetObjEquiv _ n).symm _) z.2) = _
          rw [Equiv.apply_symm_apply]
          rfl })
    fun {m n} f ↦ by
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      ext z
      exact Prod.ext rfl (TopCat.toSSetObjEquiv_naturality_apply f.unop s z.2)

private theorem nonempty_iso_of_hasSimplicialHomotopyInverse {A B : KanCat.{u}} (f : A.obj ⟶ B.obj)
    (hf : HasSimplicialHomotopyInverse f) :
    Nonempty (HomotopyCategory.mk (spaces.ofKan A) ≅ HomotopyCategory.mk (spaces.ofKan B)) :=
  ⟨@asIso _ _ _ _ _ (isIso_homMk_spacesEdgeOfHom (ObjectProperty.homMk f) hf)⟩

omit [LocallyCompactSpace X] in
/-- Every space is the space of global sections of a singular sheaf on `X`. -/
private theorem nonempty_iso_globalSections_singularSheaf [ContractibleSpace X] (A : KanCat.{u}) :
    Nonempty ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
      (HomotopyCategory.mk (singularSheaf |A.obj| X)) ≅ HomotopyCategory.mk (spaces.ofKan A)) := by
  have := A.property
  let T : Type u := |A.obj|
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let B : KanCat.{u} := ⟨TopCat.toSSet.obj |A.obj|, singularSet_kanComplex _⟩
  let C : KanCat.{u} := ⟨relativeSingularSet (productOver T PUnit.{u + 1}) ⊤,
    relativeSingularSet_kanComplex _ _⟩
  let D : KanCat.{u} := ⟨relativeSingularSet (productOver T X) (φ ⊤),
    relativeSingularSet_kanComplex _ _⟩
  obtain ⟨i₁⟩ := nonempty_iso_of_hasSimplicialHomotopyInverse (A := A) (B := B)
    (sSetTopAdj.unit.app A.obj) (by
      have : B.obj.KanComplex := B.property
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
          (simplicialGeometricWeakEquivalences_unit A.obj)))
  let i₂ : HomotopyCategory.mk (spaces.ofKan B) ≅ HomotopyCategory.mk (spaces.ofKan C) :=
    (nonempty_iso_of_hasSimplicialHomotopyInverse (A := B) (B := C)
      (singularPresheafPUnitIso T).hom (by
      have : B.obj.KanComplex := B.property
      have : C.obj.KanComplex := C.property
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance)).some
  have : ContractibleSpace (φ ⊤) :=
    (Homeomorph.Set.univ X).contractibleSpace_iff.2 inferInstance
  have : ContractibleSpace (⊤ : Opens PUnit.{u + 1}) := contractibleSpace_opens_punit trivial
  obtain ⟨x⟩ := (inferInstance : Nonempty (φ ⊤))
  obtain ⟨i₃⟩ := nonempty_iso_of_hasSimplicialHomotopyInverse (A := D) (B := C)
    (singularPrecomp (.const _ x)) (hasSimplicialHomotopyInverse_singularPrecomp _)
  have h : (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}).app (op ⦋0⦌)
      (singularSheaf T X) = spaces.ofKan D :=
    (evalAtVertex_functionSpaceVertexEquiv (strictPresheafDiagramOfSpace (singularPresheaf T X)
      (singularPresheaf_kan T)) (posetOpVertex ⊤)).trans (strictPresheafDiagram_vertex _ _ _ _)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h) ≪≫ i₃ ≪≫ i₂.symm ≪≫ i₁.symm⟩

/-- **Contractible spaces have trivial shape.** Let `X` be a locally compact Hausdorff space of
finite covering dimension, all of whose open subsets are paracompact. If `X` is contractible and the
contractible open subsets form a basis of its topology, then `X` has trivial shape: the constant
sheaf functor `𝒮 ⟶ Shv(X)` is fully faithful. -/
theorem hasTrivialSheafShape_of_contractibleSpace {n : ℕ} (hX : HasCoveringDimLE X n)
    [ContractibleSpace X]
    (hB : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V ≤ U, x ∈ V ∧ ContractibleSpace V) :
    HasTrivialSheafShape (ULift.{u + 1} X) := by
  rw [hasTrivialSheafShape_iff_isFullyFaithful]
  have hc := constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} X)
  obtain ⟨adj⟩ := hc.nonempty_adjunction
  refine (hc.isFullyFaithful_iff_isIso_unit adj).2 fun K ↦ ?_
  induction K using HomotopyCategory.rec with | mk K => ?_
  obtain ⟨A, rfl⟩ : ∃ A, spaces.ofKan A = K :=
    ⟨spaces.vertexEquiv K, spaces.vertexEquiv.symm_apply_apply K⟩
  obtain ⟨i⟩ := nonempty_iso_globalSections_singularSheaf (X := X) A
  refine (NatTrans.isIso_app_iff_of_iso adj.unit i).1 ?_
  have := isIso_counit_singularSheaf |A.obj| hX hB adj
  have h := adj.right_triangle_components (HomotopyCategory.mk (singularSheaf |A.obj| X))
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _) h

/-- **Convex sets have trivial shape.** Let `s` be a nonempty convex subset of a normed space which
is locally compact and of finite covering dimension. Then `s` has trivial shape. -/
theorem hasTrivialSheafShape_of_convex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) [LocallyCompactSpace s] {n : ℕ}
    (hn : HasCoveringDimLE s n) : HasTrivialSheafShape (ULift.{u + 1} s) := by
  have := paracompactSpace_opens_of_metrizableSpace s
  have := hs.contractibleSpace hne
  refine hasTrivialSheafShape_of_contractibleSpace hn fun x U hx ↦ ?_
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  let V : Opens s := ⟨Metric.ball x ε, Metric.isOpen_ball⟩
  let e : V ≃ₜ (Metric.ball (x : E) ε ∩ s : Set E) :=
    { toFun v := ⟨v.1.1, v.2, v.1.2⟩
      invFun v := ⟨⟨v.1, v.2.2⟩, v.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := ((convex_ball (x : E) ε).inter hs).contractibleSpace ⟨x, Metric.mem_ball_self hε, x.2⟩
  exact ⟨V, hU, Metric.mem_ball_self hε, e.contractibleSpace⟩

/-- The unit interval has trivial shape. -/
theorem hasTrivialSheafShape_unitInterval : HasTrivialSheafShape (ULift.{1} I) :=
  hasTrivialSheafShape_of_convex (convex_Icc 0 1) ⟨0, unitInterval.zero_mem⟩
    hasCoveringDimLE_one_unitInterval

end Contractible

end

end HigherToposTheory
