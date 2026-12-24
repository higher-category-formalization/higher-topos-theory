module

public import HigherToposTheory.Chapter7.GroupNerves
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Group objects of an ordinary category and of its nerve

[HTT Example 7.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743) (April 9, 2017,
printed p. 725): for an ordinary category `C` with finite products, a categorical equivalence
relates the nerve of `Grp(C)` to `Grp(N(C))`, the group objects of `N(C)` from
Definition 7.2.2.1.

Group objects of `C` are Mathlib's `Grp C`, for a cartesian monoidal structure on `C`
(`CartesianMonoidalCategory.ofHasFiniteProducts` when `C` has finite products). Their
description by group structures on the sets `Hom(Y, X)`, natural in `Y`, is Mathlib's
`yonedaGrp`, which is fully faithful (`yonedaGrpFullyFaithful`) with essential image the
presheaves of groups whose underlying presheaf of sets is representable (`essImage_yonedaGrp`).

* `isOrdinaryGroupObject_iff_forall_isSetGroupObject`: `V` satisfies `IsOrdinaryGroupObject`
  exactly when every simplicial set `Hom(Y, V_•)` satisfies `IsSetGroupObject`.
* `barConstruction C : Grp C ⥤ IsOrdinaryGroupObject.FullSubcategory` sends a group object `G` to
  a simplicial object `B G` with `Hom(Y, B G) ≅ N(Hom(Y, G))`, the nerve of the group
  `Hom(Y, G)`, naturally in `Y` and in `G` (`barConstructionCompIso`; `barConstructionHomIso`
  at a single `Y`). Its degree-`n` term is the power `Gⁿ` (`barConstructionObjIso`).
* `barConstruction` is an equivalence (`barConstruction_isEquivalence`): both sides embed fully
  faithfully into simplicial presheaves on `C`, by `Hom(-, V_•)` and by
  `Y ↦ N(Hom(Y, G))`, with the same essential image.
* `isCategoricalEquivalence_nerveMap_barConstruction`: **HTT Example 7.2.2.2.** The nerve of
  `barConstruction`, followed by `groupObjectsNerveIso`, is a categorical equivalence
  `N(Grp C) ⟶ Grp(N(C))`.

Universe scope: `C : Type u` with `SmallCategory C`. A large category `C : Type (u + 1)` with
`Category.{u} C` enters through `AsSmall.{u + 1} C`, after finite products are carried over along
`AsSmall.equiv`; `Examples/OrdinaryGroupObjectsEquivalence.lean` does this for a large `C` with
finite limits.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C]

/-! ### `IsOrdinaryGroupObject` through `Hom(Y, -)` -/

private theorem nonempty_isLimit_binaryFan_mk_iff {X₁ X₂ P : C} (f : P ⟶ X₁) (g : P ⟶ X₂) :
    Nonempty (IsLimit (BinaryFan.mk f g)) ↔
      ∀ Y : C, Function.Bijective (fun x : Y ⟶ P ↦ (x ≫ f, x ≫ g)) := by
  constructor
  · rintro ⟨l⟩ Y
    refine ⟨fun x y h ↦ ?_, fun ab ↦ ?_⟩
    · rw [Prod.mk.injEq] at h
      exact BinaryFan.IsLimit.hom_ext l h.1 h.2
    · obtain ⟨m, hm₁, hm₂⟩ := BinaryFan.IsLimit.lift' l ab.1 ab.2
      exact ⟨m, Prod.ext hm₁ hm₂⟩
  · intro h
    choose lift hlift using fun (Y : C) (a : Y ⟶ X₁) (b : Y ⟶ X₂) ↦ (h Y).2 (a, b)
    refine ⟨BinaryFan.IsLimit.mk _ (fun a b ↦ lift _ a b) (fun a b ↦ ?_) (fun a b ↦ ?_)
      (fun a b m h₁ h₂ ↦ (h _).1 ?_)⟩
    · exact congrArg Prod.fst (hlift _ a b)
    · exact congrArg Prod.snd (hlift _ a b)
    · exact Prod.ext (h₁.trans (congrArg Prod.fst (hlift _ a b)).symm)
        (h₂.trans (congrArg Prod.snd (hlift _ a b)).symm)

/-- A simplicial object `V` of `C` satisfies `IsOrdinaryGroupObject` exactly when, for every
`Y : C`, the simplicial set `Hom(Y, V_•)` satisfies `IsSetGroupObject`. -/
theorem isOrdinaryGroupObject_iff_forall_isSetGroupObject (V : SimplicialObject C) :
    IsOrdinaryGroupObject V ↔ ∀ Y : C, IsSetGroupObject (V ⋙ coyoneda.obj (op Y)) := by
  have hfan (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s})
      (hS : S.Nonempty) (hT : T.Nonempty) :
      Nonempty (IsLimit (faceBinaryFan V S T s h)) ↔ ∀ Y : C, Function.Bijective
        (fun x : Y ⟶ V.obj (op ⦋n⦌) ↦
          (x ≫ V.map (faceInclusion S hS).op, x ≫ V.map (faceInclusion T hT).op)) := by
    rw [faceBinaryFan_eq V S T s h hS hT]
    exact nonempty_isLimit_binaryFan_mk_iff _ _
  constructor
  · rintro ⟨⟨t⟩, hf⟩ Y
    exact ⟨⟨⟨⟨t.from Y⟩, fun f ↦ t.hom_ext _ _⟩⟩, fun n S T s hU hI hS hT ↦
      (hfan n S T s hI hS hT).1 (hf n S T s hU hI) Y⟩
  · intro h
    refine ⟨⟨IsTerminal.ofUniqueHom (fun Y ↦ (h Y).1.some.default)
      (fun Y m ↦ (h Y).1.some.uniq m)⟩, fun n S T s hU hI ↦ ?_⟩
    have hS : S.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).1⟩
    have hT : T.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).2⟩
    exact (hfan n S T s hI hS hT).2 fun Y ↦ (h Y).2 n S T s hU hI hS hT

/-! ### Two embeddings into simplicial presheaves -/

variable [CartesianMonoidalCategory C]

variable (C) in
/-- `V ↦ Hom(-, V_•)` on the full subcategory `IsOrdinaryGroupObject`. -/
private abbrev homPresheaves :
    (IsOrdinaryGroupObject (C := C)).FullSubcategory ⥤ SimplicialObject (Cᵒᵖ ⥤ Type u) :=
  IsOrdinaryGroupObject.ι ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ C (Cᵒᵖ ⥤ Type u)).obj yoneda

variable (C) in
/-- `G ↦ (Y ↦ N(Hom(Y, G)))` on group objects. -/
private abbrev nervePresheaves : Grp C ⥤ SimplicialObject (Cᵒᵖ ⥤ Type u) :=
  yonedaGrp ⋙ (Functor.whiskeringRight Cᵒᵖ GrpCat.{u} SSet.{u}).obj groupNerve ⋙
    Functor.flipping.functor

private def homPresheavesFullyFaithful : (homPresheaves C).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι _).comp (Yoneda.fullyFaithful.whiskeringRight _)

private def nervePresheavesFullyFaithful : (nervePresheaves C).FullyFaithful :=
  yonedaGrpFullyFaithful.comp
    ((groupNerveFullyFaithful.whiskeringRight _).comp Functor.flipping.fullyFaithfulFunctor)

private instance : (homPresheaves C).Full := homPresheavesFullyFaithful.full

private instance : (homPresheaves C).Faithful := homPresheavesFullyFaithful.faithful

/-- Maps into a finite power `Gⁿ` are `n`-tuples of maps into `G`. -/
private def piHomEquiv (Y X : C) (n : ℕ) : (Y ⟶ ∏ᶜ fun _ : Fin n ↦ X) ≃ (Fin n → (Y ⟶ X)) where
  toFun p i := p ≫ Pi.π _ i
  invFun a := Pi.lift a
  left_inv p := Pi.hom_ext _ _ fun i ↦ by simp
  right_inv a := funext fun i ↦ by simp

/-- Level `n` of `Y ↦ N(Hom(Y, G))` is represented by the power `Gⁿ`. -/
private def powIso (G : Grp C) (n : SimplexCategoryᵒᵖ) :
    yoneda.obj (∏ᶜ fun _ : Fin n.unop.len ↦ G.X) ≅ ((nervePresheaves C).obj G).obj n :=
  NatIso.ofComponents (fun Y ↦ Equiv.toIso ((piHomEquiv Y.unop G.X n.unop.len).trans
    (groupNerveSimplexEquiv ((yonedaGrp.obj G).obj Y) n.unop.len).symm)) fun {Y Y'} g ↦ by
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      apply (groupNerveSimplexEquiv ((yonedaGrp.obj G).obj Y') n.unop.len).injective
      change (groupNerveSimplexEquiv _ _) ((groupNerveSimplexEquiv _ _).symm
          (piHomEquiv Y'.unop G.X n.unop.len (g.unop ≫ p))) = (groupNerveSimplexEquiv _ _)
        ((groupNerve.map ((yonedaGrp.obj G).map g)).app n ((groupNerveSimplexEquiv _ _).symm
          (piHomEquiv Y.unop G.X n.unop.len p)))
      rw [groupNerveSimplexEquiv_naturality]
      refine ((groupNerveSimplexEquiv _ _).apply_symm_apply _).trans (Eq.trans ?_
        (congrArg _ ((groupNerveSimplexEquiv _ _).apply_symm_apply _)).symm)
      funext i
      exact Category.assoc _ _ _

private theorem essImage_homPresheaves (G : Grp C) :
    (homPresheaves C).essImage ((nervePresheaves C).obj G) := by
  have hJ (n : SimplexCategoryᵒᵖ) : yoneda.essImage (((nervePresheaves C).obj G).obj n) :=
    ⟨_, ⟨powIso G n⟩⟩
  let e := Functor.essImage.liftFunctorCompIso _ yoneda hJ
  have hV : IsOrdinaryGroupObject (Functor.essImage.liftFunctor _ yoneda hJ) := by
    rw [isOrdinaryGroupObject_iff_forall_isSetGroupObject]
    intro Y
    exact (isSetGroupObject_groupNerve ((yonedaGrp.obj G).obj (op Y))).of_iso
      (Functor.isoWhiskerRight e ((evaluation Cᵒᵖ (Type u)).obj (op Y))).symm
  exact ⟨⟨_, hV⟩, ⟨e⟩⟩

private theorem essImage_nervePresheaves (V : (IsOrdinaryGroupObject (C := C)).FullSubcategory) :
    (nervePresheaves C).essImage ((homPresheaves C).obj V) := by
  let K : Cᵒᵖ ⥤ SSet.{u} := ((homPresheaves C).obj V).flip
  have hK (Y : Cᵒᵖ) : groupNerve.essImage (K.obj Y) := by
    rw [essImage_groupNerve]
    exact (isOrdinaryGroupObject_iff_forall_isSetGroupObject V.obj).1 V.property Y.unop
  let eP := Functor.essImage.liftFunctorCompIso K groupNerve hK
  let α : yoneda.obj (V.obj.obj (op ⦋1⦌)) ≅
      Functor.essImage.liftFunctor K groupNerve hK ⋙ forget GrpCat :=
    (Functor.isoWhiskerRight eP ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌))).symm ≪≫
      Functor.isoWhiskerLeft _ groupNerveOneIso
  have hP : yonedaGrp.essImage (Functor.essImage.liftFunctor K groupNerve hK) := by
    rw [essImage_yonedaGrp]
    exact ⟨_, ⟨Functor.representableByEquiv.symm α⟩⟩
  obtain ⟨G, ⟨β⟩⟩ := hP
  exact ⟨G, ⟨Functor.flipping.functor.mapIso (Functor.isoWhiskerRight β groupNerve ≪≫ eP) ≪≫
    eqToIso (Functor.flip_flip _)⟩⟩

/-! ### The bar construction -/

variable (C) in
/-- The bar construction: the simplicial object `B G` of `C` with `Hom(Y, B G) ≅ N(Hom(Y, G))`,
the nerve of the group `Hom(Y, G)`, naturally in `Y` and in `G` (`barConstructionCompIso`;
`barConstructionHomIso` at a single `Y`). Its degree-`n` term is `Gⁿ`
(`barConstructionObjIso`). -/
def barConstruction : Grp C ⥤ (IsOrdinaryGroupObject (C := C)).FullSubcategory :=
  Functor.essImage.liftFunctor (nervePresheaves C) (homPresheaves C) essImage_homPresheaves

/-- The defining natural isomorphism of the bar construction: as simplicial presheaves on `C`,
`[n] ↦ Hom(-, (B G)_n)` is `Y ↦ N(Hom(Y, G))`, naturally in `G`. Evaluated at `[n]` and `Y`, it
is a natural bijection between `Y ⟶ (B G)_n` and the `n`-simplices of the nerve of the group
`Y ⟶ G`. -/
def barConstructionCompIso :
    barConstruction C ⋙ (IsOrdinaryGroupObject (C := C)).ι ⋙
        (Functor.whiskeringRight SimplexCategoryᵒᵖ C (Cᵒᵖ ⥤ Type u)).obj yoneda ≅
      yonedaGrp ⋙ (Functor.whiskeringRight Cᵒᵖ GrpCat.{u} SSet.{u}).obj groupNerve ⋙
        Functor.flipping.functor :=
  Functor.essImage.liftFunctorCompIso _ _ _

/-- `Hom(Y, B G)` is the nerve of the group `Hom(Y, G)`, for a single `Y`; these are the
components of `barConstructionCompIso`. -/
def barConstructionHomIso (G : Grp C) (Y : C) :
    ((barConstruction C).obj G).obj ⋙ coyoneda.obj (op Y) ≅
      groupNerve.obj ((yonedaGrp.obj G).obj (op Y)) :=
  Functor.isoWhiskerRight (barConstructionCompIso.app G) ((evaluation Cᵒᵖ (Type u)).obj (op Y))

/-- The degree-`n` term of the bar construction of `G` is the power `Gⁿ`. -/
def barConstructionObjIso (G : Grp C) (n : ℕ) :
    ((barConstruction C).obj G).obj.obj (op ⦋n⦌) ≅ ∏ᶜ fun _ : Fin n ↦ G.X :=
  Yoneda.fullyFaithful.preimageIso
    ((barConstructionCompIso.app G).app (op ⦋n⦌) ≪≫ (powIso G (op ⦋n⦌)).symm)

/-- The bar construction is an equivalence onto the simplicial objects satisfying
`IsOrdinaryGroupObject`. -/
instance barConstruction_isEquivalence : (barConstruction C).IsEquivalence := by
  have h : (barConstruction C).FullyFaithful :=
    (nervePresheavesFullyFaithful.ofIso barConstructionCompIso.symm).ofCompFaithful
  refine { faithful := h.faithful, full := h.full, essSurj := ⟨fun V ↦ ?_⟩ }
  obtain ⟨G, ⟨e⟩⟩ := essImage_nervePresheaves V
  exact ⟨G, ⟨homPresheavesFullyFaithful.preimageIso (barConstructionCompIso.app G ≪≫ e)⟩⟩

variable (C) in
/-- `Grp C` is equivalent to the full subcategory `IsOrdinaryGroupObject` of `Fun(Δᵒᵖ, C)`. -/
def barConstructionEquivalence : Grp C ≌ (IsOrdinaryGroupObject (C := C)).FullSubcategory :=
  (barConstruction C).asEquivalence

variable (C) in
/-- **HTT Example 7.2.2.2.** For a small category `C` with a cartesian monoidal structure (for
instance, finite products), the nerve of the bar construction followed by
`groupObjectsNerveIso` is a categorical equivalence `N(Grp C) ⟶ Grp(N(C))`. -/
theorem isCategoricalEquivalence_nerveMap_barConstruction :
    SimplicialMap.IsCategoricalEquivalence
      (nerveMap (barConstruction C) ≫ (groupObjectsNerveIso (C := C)).hom) :=
  isCategoricalEquivalence_nerveMap_comp_groupObjectsNerveIso (barConstruction C)

end

end HigherToposTheory
