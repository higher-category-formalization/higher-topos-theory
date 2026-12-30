module

public import HigherToposTheory.Chapter2.NerveCategoryOfElements
public import HigherToposTheory.Chapter4.RelativeNerveComparison
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelPushout

/-!
# Relative nerves of diagrams of sets

For a small ordinary category and a covariant set-valued functor, the relative nerve
of its diagram of constant simplicial sets is the nerve of its category of elements.
This comparison is a prerequisite for computing the colimit of a sieve of
representables in [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597),
including the application in Warning 7.2.2.31 (April 2017). The actual augmentation
is identified with an ordinary functor to a discrete category. Applying Quillen’s
Theorem A to its comma categories gives a strict Kan colimit criterion.
For the canonical element-indexed cocone of representables, each comma
category has an initial identity factorization, so the cocone evaluated at
every object is a colimit in spaces.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve


variable {C : Type u} [SmallCategory C] (F : C ⥤ Type u)

/-- The constant simplicial set diagram associated to a functor to sets. -/
abbrev discreteDiagram : C ⥤ SSet.{u} :=
  F ⋙ SimplicialObject.const (Type u)

private theorem discreteValue_restrict {A : Type u} {n m : ℕ}
    (a : ⦋n⦌ ⟶ ⦋m⦌)
    (v : (Δ[m] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj A) :
    (SSet.yonedaEquiv (SSet.stdSimplex.map a ≫ v) : A) = SSet.yonedaEquiv v := by
  exact (SSet.yonedaEquiv_naturality a v).symm

/-- The value of a relative simplex at each indexing vertex, as an element of the set. -/
@[expose] def discreteValue {n : ℕ} (x : Simplex (discreteDiagram F) n) (j : Fin (n + 1)) :
    F.obj (x.base.obj j) :=
  SSet.yonedaEquiv (x.value j)

theorem discreteValue_compatible {n : ℕ} (x : Simplex (discreteDiagram F) n)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    F.map (x.base.map (homOfLE h)) (discreteValue F x i) = discreteValue F x j := by
  have e := congrArg SSet.yonedaEquiv (x.compatible h)
  rw [discreteValue_restrict, SSet.yonedaEquiv_comp] at e
  exact e.symm

/-- A relative simplex gives the chain of its indexing vertices with their elements. -/
@[expose] def simplexToElements {n : ℕ} (x : Simplex (discreteDiagram F) n) :
    ComposableArrows F.Elements n where
  obj i := F.elementsMk (x.base.obj i) (discreteValue F x i)
  map {i j} f := Functor.Elements.homMk (x.base.map f)
    (by
      have h : i ≤ j := leOfHom f
      have hf : homOfLE h = f := Subsingleton.elim _ _
      simpa only [hf] using discreteValue_compatible F x h)
  map_id _ := Functor.Elements.hom_ext (x.base.map_id _)
  map_comp _ _ := Functor.Elements.hom_ext (x.base.map_comp _ _)

/-- A simplex of the ordinary category of elements supplies the constant prefix maps. -/
@[expose] def simplexFromElements {n : ℕ} (x : ComposableArrows F.Elements n) :
    Simplex (discreteDiagram F) n where
  base := x ⋙ Functor.Elements.π F
  value j := SSet.yonedaEquiv.symm (x.obj j).val
  compatible {i j} h := by
    apply SSet.yonedaEquiv.injective
    rw [discreteValue_restrict, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (x.map (homOfLE h)).map_val.symm

theorem simplexToElements_projection {n : ℕ} (x : Simplex (discreteDiagram F) n) :
    simplexToElements F x ⋙ Functor.Elements.π F = x.base := rfl

theorem simplexFromElements_to {n : ℕ} (x : Simplex (discreteDiagram F) n) :
    simplexFromElements F (simplexToElements F x) = x := by
  refine Simplex.ext_value (simplexToElements_projection F x) ?_
  intro j
  exact heq_of_eq (Equiv.symm_apply_apply _ _)

theorem simplexToElements_from {n : ℕ} (x : ComposableArrows F.Elements n) :
    simplexToElements F (simplexFromElements F x) = x := by
  have h (i : Fin (n + 1)) : (simplexToElements F (simplexFromElements F x)).obj i = x.obj i := by
    change F.elementsMk (x.obj i).obj (discreteValue F (simplexFromElements F x) i) = x.obj i
    have hv : discreteValue F (simplexFromElements F x) i = (x.obj i).val :=
      Equiv.apply_symm_apply _ _
    rw [hv]
  refine CategoryTheory.Functor.ext h fun i j f ↦ Functor.Elements.hom_ext ?_
  have hi : (Functor.Elements.π F).map (eqToHom (h i)) = 𝟙 (x.obj i).obj := by
    rw [eqToHom_map]
    rfl
  have hj : (Functor.Elements.π F).map (eqToHom (h j).symm) = 𝟙 (x.obj j).obj := by
    rw [eqToHom_map]
    rfl
  change (x.map f).hom =
    (Functor.Elements.π F).map (eqToHom (h i)) ≫ (x.map f).hom ≫
      (Functor.Elements.π F).map (eqToHom (h j).symm)
  rw [hi, hj]
  exact ((Category.id_comp _).trans (Category.comp_id (x.map f).hom)).symm

theorem discreteValue_simplex_restrict {d e : SimplexCategory} (a : d ⟶ e)
    (x : Simplex (discreteDiagram F) e.len) (i : Fin (d.len + 1)) :
    discreteValue F (x.restrict a) i = discreteValue F x (a.toOrderHom i) :=
  discreteValue_restrict _ _

/-- The canonical comparison from the relative nerve to the ordinary nerve. -/
@[expose] def relativeNerveToElements : relativeNerve (discreteDiagram F) ⟶ nerve F.Elements where
  app _ := ↾fun x ↦ simplexToElements F x
  naturality {d e} a := by
    ext x
    change Simplex (discreteDiagram F) d.unop.len at x
    change simplexToElements F (x.restrict a.unop) =
      (nerve F.Elements).map a (simplexToElements F x)
    have h (i : Fin (e.unop.len + 1)) :
        (simplexToElements F (x.restrict a.unop)).obj i =
          ((nerve F.Elements).map a (simplexToElements F x)).obj i := by
      change F.elementsMk (x.base.obj (a.unop.toOrderHom i))
          (discreteValue F (x.restrict a.unop) i) =
        F.elementsMk _ (discreteValue F x (a.unop.toOrderHom i))
      rw [discreteValue_simplex_restrict]
    refine CategoryTheory.Functor.ext h fun i j f ↦ Functor.Elements.hom_ext ?_
    let y := (nerve F.Elements).map a (simplexToElements F x)
    have hi : (Functor.Elements.π F).map (eqToHom (h i)) = 𝟙 (y.obj i).obj := by
      rw [eqToHom_map]
      rfl
    have hj : (Functor.Elements.π F).map (eqToHom (h j).symm) = 𝟙 (y.obj j).obj := by
      rw [eqToHom_map]
      rfl
    change (y.map f).hom =
      (Functor.Elements.π F).map (eqToHom (h i)) ≫ (y.map f).hom ≫
        (Functor.Elements.π F).map (eqToHom (h j).symm)
    rw [hi, hj]
    exact ((Category.id_comp _).trans (Category.comp_id (y.map f).hom)).symm

instance : IsIso (relativeNerveToElements F) := by
  let (d : SimplexCategoryᵒᵖ) : IsIso ((relativeNerveToElements F).app d) := by
    rw [isIso_iff_bijective]
    exact (Equiv.mk (simplexToElements F) (simplexFromElements F)
      (simplexFromElements_to F) (simplexToElements_from F)).bijective
  exact NatIso.isIso_of_isIso_app _

/-- The actual relative nerve of the discrete diagram is the nerve of the elements. -/
noncomputable def relativeNerveElementsIso : relativeNerve (discreteDiagram F) ≅ nerve F.Elements :=
  asIso (relativeNerveToElements F)

@[reassoc]
theorem relativeNerveToElements_projection :
    relativeNerveToElements F ≫ nerveMap (Functor.Elements.π F) =
      relativeNerveProjection (discreteDiagram F) := rfl

section Augmentation

variable {F} {A : Type u}

/-- The cocone on a set-valued diagram induces the functor sending an element to its image
in the discrete target. -/
@[expose] def elementsCoconeFunctor (ι : F ⟶ (Functor.const C).obj A) :
    F.Elements ⥤ Discrete A where
  obj e := Discrete.mk (ι.app e.obj e.val)
  map {e e'} f := Discrete.eqToHom (by
    change ι.app e.obj e.val = ι.app e'.obj e'.val
    rw [← f.map_val]
    exact (ι.naturality_apply f.hom e.val).symm)

/-- A chain of a discrete category is determined by its first vertex. -/
private theorem discreteChainObj {n : ℕ} (x : ComposableArrows (Discrete A) n)
    (i : Fin (n + 1)) : x.obj 0 = x.obj i :=
  congrArg Discrete.mk (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le i))))

/-- The nerve of the discrete category on a set is its constant simplicial set. -/
@[expose] def discreteNerveToConstant (A : Type u) :
    nerve (Discrete A) ⟶ (SimplicialObject.const (Type u)).obj A where
  app _ := ↾fun x ↦ (x.obj 0).as
  naturality {d e} a := by
    ext x
    exact (congrArg Discrete.as (discreteChainObj x (a.unop.toOrderHom 0))).symm

instance isIso_discreteNerveToConstant (A : Type u) : IsIso (discreteNerveToConstant A) := by
  let (d : SimplexCategoryᵒᵖ) : IsIso ((discreteNerveToConstant A).app d) := by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · intro x y h
      have he : x.obj 0 = y.obj 0 := congrArg Discrete.mk h
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      exact (discreteChainObj x i).symm.trans (he.trans (discreteChainObj y i))
    · intro a
      exact ⟨(Functor.const _).obj (Discrete.mk a), rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- The corresponding cocone on the constant simplicial set diagram. -/
@[expose] def discreteCocone (c : Cocone F) : Cocone (discreteDiagram F) :=
  (SimplicialObject.const (Type u)).mapCocone c

/-- The augmentation of the relative nerve is the actual nerve of the element cocone
functor, followed by the discrete-nerve comparison. -/
theorem relativeNerveCoconeMap_discrete (c : Cocone F) :
    relativeNerveCoconeMap (discreteCocone c).ι =
      relativeNerveToElements F ≫ nerveMap (elementsCoconeFunctor c.ι) ≫
        discreteNerveToConstant c.pt := by
  ext d x
  rcases d with ⟨⟨n⟩⟩
  change Simplex (discreteDiagram F) n at x
  let j := Fin.last n
  change (relativeNerveCoconeMap (discreteCocone c).ι).app (op ⦋n⦌) x =
    c.ι.app (x.base.obj 0) (discreteValue F x 0)
  rw [relativeNerveCoconeMap_app, SSet.yonedaEquiv_comp]
  change c.ι.app (x.base.obj j) (discreteValue F x j) =
    c.ι.app (x.base.obj 0) (discreteValue F x 0)
  have h := discreteValue_compatible F x (Fin.zero_le j)
  rw [← h]
  exact c.ι.naturality_apply (x.base.map (homOfLE (Fin.zero_le j))) _

theorem discreteDiagram_op : discreteDiagram F ⋙ SSet.opFunctor = discreteDiagram F := rfl

/-- Quillen's Theorem A applied to the element cocone gives the weak equivalence
of the actual relative-nerve augmentation. -/
theorem geometric_discreteCocone (c : Cocone F)
    (h : ∀ a : c.pt, IsWeaklyContractible
      (nerve (StructuredArrow (Discrete.mk a) (elementsCoconeFunctor c.ι)))) :
    simplicialGeometricWeakEquivalences (relativeNerveCoconeMap (discreteCocone c).ι) := by
  rw [relativeNerveCoconeMap_discrete]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
      (elementsCoconeFunctor c.ι) (fun a ↦ h a.as))
    (@MorphismProperty.of_isIso _ _ simplicialGeometricWeakEquivalences _ _ _ _ _
      (isIso_discreteNerveToConstant c.pt))

/-- If the category of elements over each target value has weakly contractible nerve,
the actual strict Kan cocone is a colimit in spaces. -/
theorem isColimitDiagram_discreteCocone (c : Cocone F)
    (h : ∀ a : c.pt, IsWeaklyContractible
      (nerve (StructuredArrow (Discrete.mk a) (elementsCoconeFunctor c.ι)))) :
    IsColimitDiagram (strictKanCoconeNerve (discreteCocone c)
      (fun x ↦ kanComplex_const (F.obj x)) (kanComplex_const c.pt)) := by
  apply (isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap
    (discreteCocone c) _ _).2
  exact geometric_discreteCocone c h

end Augmentation

section PresheafDensity

variable {D : Type u} [SmallCategory D] (P : Dᵒᵖ ⥤ Type u) (d : D)

/-- Evaluate the representables indexed by the ordinary category of elements
of a set-valued presheaf at one object. The index category is opposite to the
category of elements of the contravariant functor. -/
@[expose] def elementsRepresentablesAt : P.Elementsᵒᵖ ⥤ Type u where
  obj e := d ⟶ e.unop.obj.unop
  map f := ↾fun g ↦ g ≫ f.unop.hom.unop
  map_id _ := by
    ext g
    exact Category.comp_id g
  map_comp _ _ := by
    ext g
    exact (Category.assoc _ _ _).symm

/-- The ordinary evaluation of the canonical Yoneda cocone on a presheaf. -/
@[expose] def elementsRepresentablesCocone : Cocone (elementsRepresentablesAt P d) where
  pt := P.obj (op d)
  ι :=
    { app e := ↾fun g ↦ P.map g.op e.unop.val
      naturality {e e'} f := by
        ext g
        change d ⟶ e.unop.obj.unop at g
        change P.map (g ≫ f.unop.hom.unop).op e'.unop.val = P.map g.op e.unop.val
        rw [op_comp, P.map_comp, comp_apply]
        exact congrArg (P.map g.op) f.unop.map_val }

/-- The identity factorization of a specified element is an object of the
comma category of factorizations of that element. -/
@[expose] def elementsRepresentablesFiberPoint (x : P.obj (op d)) :
    StructuredArrow (Discrete.mk x)
      (elementsCoconeFunctor (elementsRepresentablesCocone P d).ι) :=
  StructuredArrow.mk (Y := (elementsRepresentablesAt P d).elementsMk
    (op (P.elementsMk (op d) x)) (𝟙 d))
    (Discrete.eqToHom (by
      change x = P.map (𝟙 d).op x
      rw [op_id, P.map_id]
      rfl))

theorem elementsRepresentablesFiberPoint_isInitial (x : P.obj (op d)) :
    Nonempty (IsInitial (elementsRepresentablesFiberPoint P d x)) := by
  refine ⟨IsInitial.ofUniqueHom (fun e ↦ ?_) (fun e f ↦ ?_)⟩
  · let g := e.right.val
    have hg : x = P.map g.op e.right.obj.unop.val :=
      Discrete.eq_of_hom e.hom
    let k : op (P.elementsMk (op d) x) ⟶ e.right.obj :=
      (Functor.Elements.homMk g.op hg.symm).op
    let k' : (elementsRepresentablesFiberPoint P d x).right ⟶ e.right :=
      Functor.Elements.homMk k (by
        change (𝟙 d) ≫ g = g
        exact Category.id_comp g)
    exact StructuredArrow.homMk k' (Subsingleton.elim _ _)
  · apply StructuredArrow.hom_ext
    apply Functor.Elements.hom_ext
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    -- The arrow is determined by its value on the identity factorization.
    have hf := f.right.map_val
    change (𝟙 d) ≫ f.right.hom.unop.hom.unop = e.right.val at hf
    change f.right.hom.unop.hom = e.right.val.op
    exact congrArg Quiver.Hom.op ((Category.id_comp _).symm.trans hf)

/-- For any ordinary presheaf of sets, its element-indexed diagram of representables
evaluated at any object has the canonical colimit in spaces. -/
theorem isColimitDiagram_elementsRepresentablesCocone :
    IsColimitDiagram (strictKanCoconeNerve (discreteCocone (elementsRepresentablesCocone P d))
      (fun e ↦ kanComplex_const ((elementsRepresentablesAt P d).obj e))
      (kanComplex_const (P.obj (op d)))) := by
  apply isColimitDiagram_discreteCocone
  intro x
  obtain ⟨h⟩ := elementsRepresentablesFiberPoint_isInitial P d x
  exact isWeaklyContractible_nerve_of_isInitial h

end PresheafDensity

end HigherToposTheory.RelativeNerve
