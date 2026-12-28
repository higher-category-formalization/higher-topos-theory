module

public import HigherToposTheory.Chapter2.GrothendieckGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Categories cofibered in groupoids are Grothendieck constructions

[HTT §2.1.1, printed pp. 56–57](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=74)
(April 9, 2017), the discussion between Example 2.1.1.2 and Proposition 2.1.1.3.

For a functor `χ : D ⥤ Gpd` the source observes that `χ(d)` is recovered as the fiber of
the Grothendieck construction over `d` (`grothendieckFiberEquivalence`). It then states
that Example 2.1.1.2 admits a converse. Let `F : C ⥤ D` exhibit `C` as cofibered in
groupoids over `D`.

* Every fiber of `F` is a groupoid (`CofiberedInGroupoids.isGroupoid_fiber`).
* An arrow `f : d ⟶ d'` and an object of the fiber over `d` have a lift, whose target is
  unique up to a unique isomorphism of the fiber over `d'`
  (`CofiberedInGroupoids.exists_isHomLift`,
  `CofiberedInGroupoids.existsUnique_fiber_comparison`).
* The assignment `d ↦ C_d` is not strictly functorial. The source's first remedy replaces
  the fiber by the category of functors `G : D_{d/} ⥤ C` over `D`. This is
  `UnderSection F d`. Evaluation at the identity of `d` is an equivalence onto the fiber
  (`UnderSection.eval_isEquivalence`), so `UnderSection F d` is a groupoid
  (`UnderSection.isGroupoid`), and it depends on `d` strictly functorially
  (`underSectionFunctor`, `underSectionGroupoids`).
* The Grothendieck construction of this strict functor is equivalent to `C` over `D`
  (`underSectionComparison`, `underSectionComparison_comp`,
  `underSectionComparison_isEquivalence`).

The Book's `CofiberedInGroupoids` is compared with Mathlib's strongly co-Cartesian arrows
in `cofiberedInGroupoids_iff_isStronglyCocartesian`.
-/

public section

open CategoryTheory Functor

universe u v w₁ w₂

namespace HigherToposTheory

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}

/-! ### Cofibered in groupoids and strongly co-Cartesian arrows -/

/-- In a category cofibered in groupoids, every arrow is strongly co-Cartesian over the
arrow it lifts. -/
theorem CofiberedInGroupoids.isStronglyCocartesian (hF : CofiberedInGroupoids F)
    {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) [F.IsHomLift f φ] :
    F.IsStronglyCocartesian f φ := by
  subst_hom_lift F f φ
  refine { universal_property' := fun {b'} g φ' _ ↦ ?_ }
  have hfac : F.map φ ≫ g = F.map φ' := IsHomLift.eq_of_isHomLift F (F.map φ ≫ g) φ'
  obtain ⟨k, hk⟩ := (hF.2 φ b').surjective ⟨(φ', g), hfac⟩
  have hk₁ : φ ≫ k = φ' := congrArg (fun s ↦ s.val.1) hk
  have hk₂ : F.map k = g := congrArg (fun s ↦ s.val.2) hk
  subst hk₂
  refine ⟨k, ⟨inferInstance, hk₁⟩, ?_⟩
  rintro l ⟨hl, hl₁⟩
  have hl₂ : F.map k = F.map l := IsHomLift.eq_of_isHomLift F (F.map k) l
  exact (hF.2 φ b').injective (Subtype.ext (Prod.ext (hl₁.trans hk₁.symm) hl₂.symm))

/-- The universal property of an arrow of a category cofibered in groupoids, with the
lifting hypotheses as explicit arguments: existence. -/
theorem CofiberedInGroupoids.exists_desc (hF : CofiberedInGroupoids F)
    {R S T : D} {a b c : C} (f : R ⟶ S) (φ : a ⟶ b) (g : S ⟶ T) (φ' : a ⟶ c)
    (hφ : F.IsHomLift f φ) (hφ' : F.IsHomLift (f ≫ g) φ') :
    ∃ ψ : b ⟶ c, F.IsHomLift g ψ ∧ φ ≫ ψ = φ' := by
  have := hF.isStronglyCocartesian f φ
  exact ⟨IsStronglyCocartesian.map F f φ rfl φ',
    IsStronglyCocartesian.map_isHomLift F f φ rfl φ', IsStronglyCocartesian.fac F f φ rfl φ'⟩

/-- The universal property of an arrow of a category cofibered in groupoids, with the
lifting hypotheses as explicit arguments: uniqueness. -/
theorem CofiberedInGroupoids.hom_ext (hF : CofiberedInGroupoids F)
    {R S T : D} {a b c : C} (f : R ⟶ S) (φ : a ⟶ b) (g : S ⟶ T) {ψ ψ' : b ⟶ c}
    (hφ : F.IsHomLift f φ) (hψ : F.IsHomLift g ψ) (hψ' : F.IsHomLift g ψ')
    (h : φ ≫ ψ = φ ≫ ψ') : ψ = ψ' := by
  have := hF.isStronglyCocartesian f φ
  exact IsStronglyCocartesian.ext F f φ g h

private theorem isHomLift_comp_of_id {R S : D} {a b c : C} (f : R ⟶ S) (φ : a ⟶ b)
    (ψ : b ⟶ c) (hφ : F.IsHomLift f φ) (hψ : F.IsHomLift (𝟙 S) ψ) : F.IsHomLift f (φ ≫ ψ) :=
  inferInstance

/-- In a category cofibered in groupoids, every arrow of the base lifts from every object
over its source. -/
theorem CofiberedInGroupoids.exists_isHomLift (hF : CofiberedInGroupoids F)
    {R S : D} (f : R ⟶ S) (a : C) (ha : F.obj a = R) :
    ∃ (b : C) (φ : a ⟶ b), F.IsHomLift f φ := by
  subst ha
  obtain ⟨b, φ, hb, hφ⟩ := hF.1 a S f
  subst hb
  obtain rfl : F.map φ = f := by simpa using hφ
  exact ⟨b, φ, inferInstance⟩

/-- The Book's notion of a category cofibered in groupoids (HTT Definition 2.1.1.1) in
terms of Mathlib's fibered category API: arrows of the base lift from every object over
their source, and every arrow is strongly co-Cartesian. -/
theorem cofiberedInGroupoids_iff_isStronglyCocartesian (F : C ⥤ D) :
    CofiberedInGroupoids F ↔
      (∀ (a : C) (S : D) (f : F.obj a ⟶ S), ∃ (b : C) (φ : a ⟶ b), F.IsHomLift f φ) ∧
      (∀ {a b : C} (φ : a ⟶ b), F.IsStronglyCocartesian (F.map φ) φ) := by
  constructor
  · intro hF
    exact ⟨fun a S f ↦ hF.exists_isHomLift f a rfl, fun φ ↦ hF.isStronglyCocartesian _ φ⟩
  · rintro ⟨hlift, hcocart⟩
    refine ⟨fun x y f ↦ ?_, fun {x y} f z ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨b, φ, hφ⟩ := hlift x y f
      exact ⟨b, φ, IsHomLift.codomain_eq F f φ, by
        simpa using (IsHomLift.fac F f φ).symm⟩
    · intro k l h
      have h₁ : f ≫ k = f ≫ l := congrArg (fun s ↦ s.val.1) h
      have h₂ : F.map k = F.map l := congrArg (fun s ↦ s.val.2) h
      have : F.IsStronglyCocartesian (F.map f) f := hcocart f
      have : F.IsHomLift (F.map k) l := h₂ ▸ inferInstance
      exact IsStronglyCocartesian.ext F (F.map f) f (F.map k) h₁
    · rintro ⟨⟨g, k⟩, hgk⟩
      have : F.IsStronglyCocartesian (F.map f) f := hcocart f
      have hg : F.IsHomLift (F.map f ≫ k) g := by
        have h : F.map f ≫ k = F.map g := hgk
        rw [h]
        infer_instance
      obtain ⟨l, ⟨hl, hl₁⟩, -⟩ := IsStronglyCocartesian.universal_property' (p := F)
        (f := F.map f) (φ := f) k g
      have hl₂ : k = F.map l := IsHomLift.eq_of_isHomLift F k l
      exact ⟨l, Subtype.ext (Prod.ext hl₁ hl₂.symm)⟩

/-- A category cofibered in groupoids reflects isomorphisms of the base. -/
theorem CofiberedInGroupoids.isIso_of_isHomLift (hF : CofiberedInGroupoids F)
    {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) [F.IsHomLift f φ] [IsIso f] : IsIso φ := by
  have := hF.isStronglyCocartesian f φ
  exact IsStronglyCocartesian.isIso_of_base_isIso F f φ

/-- Every fiber of a category cofibered in groupoids is a groupoid
(HTT §2.1.1, after Example 2.1.1.2). -/
theorem CofiberedInGroupoids.isGroupoid_fiber (hF : CofiberedInGroupoids F) (d : D) :
    IsGroupoid (F.Fiber d) where
  all_isIso {a b} φ := by
    have : F.IsHomLift (𝟙 d) φ.1 := φ.2
    have : IsIso φ.1 := hF.isIso_of_isHomLift (𝟙 d) φ.1
    refine ⟨⟨⟨inv φ.1, inferInstance⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (IsIso.hom_inv_id φ.1)
    · exact Subtype.ext (IsIso.inv_hom_id φ.1)

/-- The target of a lift of `f` from a given object is unique up to a unique isomorphism
of the fiber over the target of `f`. This is the sense in which the transport functor `f_!`
of HTT §2.1.1 is well defined up to isomorphism. -/
theorem CofiberedInGroupoids.existsUnique_fiber_comparison (hF : CofiberedInGroupoids F)
    {R S : D} {a b b' : C} (f : R ⟶ S) (φ : a ⟶ b) (φ' : a ⟶ b')
    [F.IsHomLift f φ] [F.IsHomLift f φ'] :
    ∃! ψ : b ⟶ b', (F.IsHomLift (𝟙 S) ψ ∧ φ ≫ ψ = φ') ∧ IsIso ψ := by
  have := hF.isStronglyCocartesian f φ
  have hφ' : F.IsHomLift (f ≫ 𝟙 S) φ' := inferInstance
  have hS : F.obj b' = S := IsHomLift.codomain_eq F f φ'
  subst hS
  obtain ⟨ψ, ⟨hψ, hψ₁⟩, huniq⟩ := IsStronglyCocartesian.universal_property' (p := F)
    (f := f) (φ := φ) (𝟙 (F.obj b')) φ'
  exact ⟨ψ, ⟨⟨hψ, hψ₁⟩, hF.isIso_of_isHomLift (𝟙 (F.obj b')) ψ⟩,
    fun ψ' h ↦ huniq ψ' h.1⟩

/-! ### Sections over undercategories -/

/-- A functor `G : D_{d/} ⥤ C` lying over `D`: the image of every arrow `h` of the
undercategory lies over the underlying arrow of `h`. By `UnderSection.functor_comp_eq` and
`UnderSection.ofEq` this is the same as the commutativity `G ⋙ F = Under.forget d` of
HTT §2.1.1. -/
structure UnderSection (F : C ⥤ D) (d : D) where
  /-- The underlying functor out of the undercategory. -/
  functor : Under d ⥤ C
  /-- The functor lies over the forgetful functor of the undercategory. -/
  isHomLift : ∀ {x y : Under d} (h : x ⟶ y), F.IsHomLift h.right (functor.map h)

namespace UnderSection

variable {d : D}

@[ext]
theorem ext {G G' : UnderSection F d} (h : G.functor = G'.functor) : G = G' := by
  cases G
  cases G'
  cases h
  rfl

/-- A section sends an object of the undercategory into the fiber over its target. -/
theorem obj_eq (G : UnderSection F d) (x : Under d) : F.obj (G.functor.obj x) = x.right := by
  have := G.isHomLift (𝟙 x)
  exact IsHomLift.domain_eq F (𝟙 x : x ⟶ x).right (G.functor.map (𝟙 x))

/-- A section commutes strictly with the projections to the base. -/
theorem functor_comp_eq (G : UnderSection F d) : G.functor ⋙ F = Under.forget d := by
  refine CategoryTheory.Functor.ext (fun x ↦ G.obj_eq x) fun x y h ↦ ?_
  have := G.isHomLift h
  exact IsHomLift.fac' F h.right (G.functor.map h)

/-- A functor out of the undercategory that commutes strictly with the projections to the
base is a section. -/
@[expose] def ofEq (G : Under d ⥤ C) (hG : G ⋙ F = Under.forget d) : UnderSection F d where
  functor := G
  isHomLift {x y} h :=
    IsHomLift.of_fac' F h.right (G.map h) (Functor.congr_obj hG x) (Functor.congr_obj hG y)
      (Functor.congr_hom hG h)

/-- Morphisms of sections are the natural transformations whose components lie over
identities, the morphisms of the fibers. -/
instance category : Category (UnderSection F d) where
  Hom G G' :=
    { α : G.functor ⟶ G'.functor // ∀ x : Under d, F.IsHomLift (𝟙 x.right) (α.app x) }
  id G := ⟨𝟙 G.functor, fun x ↦ IsHomLift.id (G.obj_eq x)⟩
  comp α β := ⟨α.1 ≫ β.1, fun x ↦ by
    have := α.2 x
    have := β.2 x
    rw [NatTrans.comp_app]
    infer_instance⟩

@[ext]
theorem hom_ext {G G' : UnderSection F d} {α β : G ⟶ G'}
    (h : ∀ x : Under d, α.1.app x = β.1.app x) : α = β :=
  Subtype.ext (NatTrans.ext (funext h))

@[simp]
theorem id_app (G : UnderSection F d) (x : Under d) :
    (𝟙 G : G ⟶ G).1.app x = 𝟙 (G.functor.obj x) :=
  rfl

@[simp]
theorem comp_app {G G' G'' : UnderSection F d} (α : G ⟶ G') (β : G' ⟶ G'') (x : Under d) :
    (α ≫ β).1.app x = α.1.app x ≫ β.1.app x :=
  rfl

theorem eqToHom_app {G G' : UnderSection F d} (h : G = G') (x : Under d) :
    (eqToHom h).1.app x = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- The canonical arrow of the undercategory from the identity of `d` to an object. -/
@[expose] def fromId (x : Under d) : Under.mk (𝟙 d) ⟶ x :=
  Under.homMk x.hom (Category.id_comp _)

@[simp]
theorem fromId_right (x : Under d) : (fromId x).right = x.hom :=
  rfl

@[reassoc (attr := simp)]
theorem fromId_comp {x y : Under d} (h : x ⟶ y) : fromId x ≫ h = fromId y := by
  ext
  simp

@[simp]
theorem fromId_mk_id : fromId (Under.mk (𝟙 d)) = 𝟙 _ := by
  ext
  simp

/-- The image under a section of the canonical arrow to `x` lies over the structure arrow
of `x`. -/
theorem isHomLift_fromId (G : UnderSection F d) (x : Under d) :
    F.IsHomLift x.hom (G.functor.map (fromId x)) :=
  G.isHomLift (fromId x)

/-- Evaluation of a section at the identity of `d`, an object of the fiber over `d`. -/
@[expose] def eval (F : C ⥤ D) (d : D) : UnderSection F d ⥤ F.Fiber d where
  obj G := ⟨G.functor.obj (Under.mk (𝟙 d)), G.obj_eq _⟩
  map α := ⟨α.1.app (Under.mk (𝟙 d)), α.2 (Under.mk (𝟙 d))⟩

@[simp]
theorem eval_obj_coe (G : UnderSection F d) :
    ((eval F d).obj G).1 = G.functor.obj (Under.mk (𝟙 d)) :=
  rfl

@[simp]
theorem eval_map_coe {G G' : UnderSection F d} (α : G ⟶ G') :
    ((eval F d).map α).1 = α.1.app (Under.mk (𝟙 d)) :=
  rfl

/-- A morphism of sections of a category cofibered in groupoids is determined by its
component at the identity of `d`. -/
theorem eval_faithful (hF : CofiberedInGroupoids F) (d : D) : (eval F d).Faithful where
  map_injective {G G'} α β h := by
    have he : α.1.app (Under.mk (𝟙 d)) = β.1.app (Under.mk (𝟙 d)) := congrArg Subtype.val h
    ext x
    have := G.isHomLift_fromId x
    have := hF.isStronglyCocartesian x.hom (G.functor.map (fromId x))
    have := α.2 x
    have := β.2 x
    refine IsStronglyCocartesian.ext F x.hom (G.functor.map (fromId x)) (𝟙 x.right) ?_
    rw [α.1.naturality, β.1.naturality, he]

/-- Every morphism between the values at the identity of `d` of two sections of a category
cofibered in groupoids extends to a morphism of sections. -/
theorem eval_full (hF : CofiberedInGroupoids F) (d : D) : (eval F d).Full where
  map_surjective {G G'} t := by
    let t' : G.functor.obj (Under.mk (𝟙 d)) ⟶ G'.functor.obj (Under.mk (𝟙 d)) := t.1
    have ht : F.IsHomLift (𝟙 d) t' := t.2
    have hG (x : Under d) : F.IsStronglyCocartesian x.hom (G.functor.map (fromId x)) := by
      have := G.isHomLift_fromId x
      exact hF.isStronglyCocartesian x.hom (G.functor.map (fromId x))
    have hG' (x : Under d) : F.IsHomLift x.hom (t' ≫ G'.functor.map (fromId x)) := by
      have := G'.isHomLift_fromId x
      infer_instance
    let a (x : Under d) : G.functor.obj x ⟶ G'.functor.obj x :=
      @IsStronglyCocartesian.map _ _ _ _ F _ _ _ _ x.hom (G.functor.map (fromId x)) (hG x)
        _ _ (𝟙 x.right) x.hom (Category.comp_id _).symm (t' ≫ G'.functor.map (fromId x))
        (hG' x)
    have ha (x : Under d) : F.IsHomLift (𝟙 x.right) (a x) := by
      have := hG x
      have := hG' x
      exact IsStronglyCocartesian.map_isHomLift F x.hom (G.functor.map (fromId x))
        (Category.comp_id _).symm (t' ≫ G'.functor.map (fromId x))
    have hfac (x : Under d) :
        G.functor.map (fromId x) ≫ a x = t' ≫ G'.functor.map (fromId x) := by
      have := hG x
      have := hG' x
      exact IsStronglyCocartesian.fac F x.hom (G.functor.map (fromId x))
        (Category.comp_id _).symm (t' ≫ G'.functor.map (fromId x))
    have hnat {x y : Under d} (h : x ⟶ y) :
        G.functor.map h ≫ a y = a x ≫ G'.functor.map h := by
      have := hG x
      have := G.isHomLift h
      have := G'.isHomLift h
      have := ha x
      have := ha y
      refine IsStronglyCocartesian.ext F x.hom (G.functor.map (fromId x)) h.right ?_
      rw [← Category.assoc, ← Functor.map_comp, fromId_comp, hfac, reassoc_of% (hfac x),
        ← Functor.map_comp, fromId_comp]
    refine ⟨⟨{ app := a, naturality := fun _ _ h ↦ hnat h }, ha⟩, ?_⟩
    apply Subtype.ext
    have h := hfac (Under.mk (𝟙 d))
    simpa using h

/-- Every object of the fiber over `d` of a category cofibered in groupoids is isomorphic
to the value at the identity of `d` of a section. -/
theorem eval_essSurj (hF : CofiberedInGroupoids F) (d : D) : (eval F d).EssSurj where
  mem_essImage c := by
    choose b φ hφ using fun x : Under d ↦ hF.exists_isHomLift x.hom c.1 c.2
    have hcocart (x : Under d) : F.IsStronglyCocartesian x.hom (φ x) :=
      hF.isStronglyCocartesian x.hom (φ x)
    let m {x y : Under d} (h : x ⟶ y) : b x ⟶ b y :=
      IsStronglyCocartesian.map F x.hom (φ x) (g := h.right) (Under.w h).symm (φ y)
    have hm {x y : Under d} (h : x ⟶ y) : F.IsHomLift h.right (m h) :=
      IsStronglyCocartesian.map_isHomLift F x.hom (φ x) (Under.w h).symm (φ y)
    have hfac {x y : Under d} (h : x ⟶ y) : φ x ≫ m h = φ y :=
      IsStronglyCocartesian.fac F x.hom (φ x) (Under.w h).symm (φ y)
    let G : UnderSection F d :=
      { functor :=
          { obj := b
            map := m
            map_id := fun x ↦ by
              have : F.IsHomLift (𝟙 x : x ⟶ x).right (𝟙 (b x)) :=
                IsHomLift.id (IsHomLift.codomain_eq F x.hom (φ x))
              exact (IsStronglyCocartesian.map_uniq F x.hom (φ x) (Under.w (𝟙 x)).symm (φ x)
                (𝟙 (b x)) (Category.comp_id _)).symm
            map_comp := fun {x y z} h k ↦ by
              have := hm h
              have := hm k
              have : F.IsHomLift (h ≫ k).right (m h ≫ m k) :=
                inferInstanceAs (F.IsHomLift (h.right ≫ k.right) (m h ≫ m k))
              exact (IsStronglyCocartesian.map_uniq F x.hom (φ x) (Under.w (h ≫ k)).symm (φ z)
                (m h ≫ m k) (by rw [reassoc_of% (hfac h), hfac k])).symm }
        isHomLift := hm }
    have hid : F.IsHomLift (𝟙 d) (φ (Under.mk (𝟙 d))) := hφ (Under.mk (𝟙 d))
    have := hF.isGroupoid_fiber d
    let e : c ⟶ (eval F d).obj G := ⟨φ (Under.mk (𝟙 d)), hid⟩
    exact ⟨G, ⟨(asIso e).symm⟩⟩

/-- Evaluation at the identity of `d` is an equivalence from the sections over the
undercategory of `d` to the fiber over `d` (HTT §2.1.1, after Example 2.1.1.2). -/
theorem eval_isEquivalence (hF : CofiberedInGroupoids F) (d : D) :
    (eval F d).IsEquivalence where
  faithful := eval_faithful hF d
  full := eval_full hF d
  essSurj := eval_essSurj hF d

/-- The category of sections over an undercategory of a category cofibered in groupoids is
a groupoid. -/
theorem isGroupoid (hF : CofiberedInGroupoids F) (d : D) : IsGroupoid (UnderSection F d) where
  all_isIso α := by
    have := eval_faithful hF d
    have := eval_full hF d
    have := hF.isGroupoid_fiber d
    exact isIso_of_fully_faithful (eval F d) α

/-! ### Strict functoriality -/

/-- Restriction of sections along `Under.map f`, the strictly functorial transport of
HTT §2.1.1. -/
@[expose] def pullback {d d' : D} (f : d ⟶ d') : UnderSection F d ⥤ UnderSection F d' where
  obj G :=
    { functor := Under.map f ⋙ G.functor
      isHomLift := fun h ↦ G.isHomLift ((Under.map f).map h) }
  map α := ⟨Functor.whiskerLeft (Under.map f) α.1, fun x ↦ α.2 ((Under.map f).obj x)⟩

@[simp]
theorem pullback_obj_functor {d d' : D} (f : d ⟶ d') (G : UnderSection F d) :
    ((pullback f).obj G).functor = Under.map f ⋙ G.functor :=
  rfl

@[simp]
theorem pullback_map_app {d d' : D} (f : d ⟶ d') {G G' : UnderSection F d} (α : G ⟶ G')
    (x : Under d') : ((pullback f).map α).1.app x = α.1.app ((Under.map f).obj x) :=
  rfl

private theorem app_congr {G G' : UnderSection F d} (α : G ⟶ G') {x y : Under d} (h : x = y) :
    α.1.app x = eqToHom (by rw [h]) ≫ α.1.app y ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- Restriction along the identity is the identity functor, as an equality of functors. -/
theorem pullback_id (d : D) : pullback (F := F) (𝟙 d) = 𝟭 (UnderSection F d) := by
  have hobj (G : UnderSection F d) : (pullback (𝟙 d)).obj G = G := by
    ext
    change Under.map (𝟙 d) ⋙ G.functor = G.functor
    rw [Under.mapId_eq]
    rfl
  refine CategoryTheory.Functor.ext hobj fun G G' α ↦ ?_
  ext x
  have hx : (Under.map (𝟙 d)).obj x = x := by rw [Under.mapId_eq]; rfl
  rw [pullback_map_app, app_congr α hx]
  simp [eqToHom_app]

/-- Restriction along a composite is the composite of the restrictions, as an equality of
functors. -/
theorem pullback_comp {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') :
    pullback (F := F) (f ≫ g) = pullback f ⋙ pullback g := by
  have hobj (G : UnderSection F d) :
      (pullback (f ≫ g)).obj G = (pullback g).obj ((pullback f).obj G) := by
    ext
    change Under.map (f ≫ g) ⋙ G.functor = Under.map g ⋙ Under.map f ⋙ G.functor
    rw [Under.mapComp_eq]
    rfl
  refine CategoryTheory.Functor.ext hobj fun G G' α ↦ ?_
  ext x
  have hx : (Under.map (f ≫ g)).obj x = (Under.map f).obj ((Under.map g).obj x) := by
    rw [Under.mapComp_eq]
    rfl
  rw [pullback_map_app, app_congr α hx]
  simp [eqToHom_app]

/-- The image under a section `G` of the arrow from the identity of `d` to `f` lies over
`f`. Its source is the value of `G` and its target is the value of the restriction of `G`
along `f`, so restriction computes the transport `f_!` of HTT §2.1.1. -/
theorem isHomLift_transport {d d' : D} (f : d ⟶ d') (G : UnderSection F d) :
    F.IsHomLift f (G.functor.map (fromId ((Under.map f).obj (Under.mk (𝟙 d'))))) := by
  have := G.isHomLift_fromId ((Under.map f).obj (Under.mk (𝟙 d')))
  have h : ((Under.map f).obj (Under.mk (𝟙 d'))).hom = f := by simp
  rwa [h] at this

/-- The identity of the Grothendieck construction of the sections is sent to an identity by
the comparison functor. -/
private theorem map_fromId_comp_eqToHom_app (G : UnderSection F d) (h : (pullback (𝟙 d)).obj G = G) :
    G.functor.map (fromId ((Under.map (𝟙 d)).obj (Under.mk (𝟙 d)))) ≫
      (eqToHom h).1.app (Under.mk (𝟙 d)) = 𝟙 _ := by
  have hx : Under.mk (𝟙 d) = (Under.map (𝟙 d)).obj (Under.mk (𝟙 d)) := by
    rw [Under.mapId_eq]
    rfl
  have hid : fromId ((Under.map (𝟙 d)).obj (Under.mk (𝟙 d))) = eqToHom hx := by
    ext
    simp [Under.eqToHom_right]
  rw [eqToHom_app, hid, eqToHom_map]
  exact eqToHom_trans _ _

/-- The comparison functor is compatible with composition in the Grothendieck construction
of the sections. -/
private theorem map_fromId_comp_app {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'')
    (G : UnderSection F d) {G' : UnderSection F d'} {G'' : UnderSection F d''}
    (α : (pullback f).obj G ⟶ G') (β : (pullback g).obj G' ⟶ G'')
    (h : (pullback (f ≫ g)).obj G = (pullback g).obj ((pullback f).obj G)) :
    G.functor.map (fromId ((Under.map (f ≫ g)).obj (Under.mk (𝟙 d'')))) ≫
        (eqToHom h ≫ (pullback g).map α ≫ β).1.app (Under.mk (𝟙 d'')) =
      (G.functor.map (fromId ((Under.map f).obj (Under.mk (𝟙 d')))) ≫
          α.1.app (Under.mk (𝟙 d'))) ≫
        G'.functor.map (fromId ((Under.map g).obj (Under.mk (𝟙 d'')))) ≫
          β.1.app (Under.mk (𝟙 d'')) := by
  have hx : (Under.map (f ≫ g)).obj (Under.mk (𝟙 d'')) =
      (Under.map f).obj ((Under.map g).obj (Under.mk (𝟙 d''))) := by
    rw [Under.mapComp_eq]
    rfl
  have hk : fromId ((Under.map (f ≫ g)).obj (Under.mk (𝟙 d''))) ≫ eqToHom hx =
      fromId ((Under.map f).obj (Under.mk (𝟙 d'))) ≫
        (Under.map f).map (fromId ((Under.map g).obj (Under.mk (𝟙 d'')))) := by
    ext
    simp
  obtain ⟨αg, hαg⟩ : ∃ αg :
      G.functor.obj ((Under.map f).obj ((Under.map g).obj (Under.mk (𝟙 d'')))) ⟶
        G'.functor.obj ((Under.map g).obj (Under.mk (𝟙 d''))),
      αg = α.1.app ((Under.map g).obj (Under.mk (𝟙 d''))) := ⟨_, rfl⟩
  obtain ⟨αe, hαe⟩ : ∃ αe : G.functor.obj ((Under.map f).obj (Under.mk (𝟙 d'))) ⟶
      G'.functor.obj (Under.mk (𝟙 d')), αe = α.1.app (Under.mk (𝟙 d')) := ⟨_, rfl⟩
  obtain ⟨βe, hβe⟩ : ∃ βe : G'.functor.obj ((Under.map g).obj (Under.mk (𝟙 d''))) ⟶
      G''.functor.obj (Under.mk (𝟙 d'')), βe = β.1.app (Under.mk (𝟙 d'')) := ⟨_, rfl⟩
  have hnat :
      G.functor.map ((Under.map f).map (fromId ((Under.map g).obj (Under.mk (𝟙 d''))))) ≫ αg =
        αe ≫ G'.functor.map (fromId ((Under.map g).obj (Under.mk (𝟙 d'')))) := by
    rw [hαg, hαe]
    exact α.1.naturality (fromId ((Under.map g).obj (Under.mk (𝟙 d''))))
  have hcomp : (eqToHom h ≫ (pullback g).map α ≫ β).1.app (Under.mk (𝟙 d'')) =
      eqToHom (congrArg G.functor.obj hx) ≫ αg ≫ βe := by
    rw [hαg, hβe, comp_app, comp_app, eqToHom_app]
    rfl
  rw [hcomp, ← hαe, ← hβe]
  calc G.functor.map (fromId ((Under.map (f ≫ g)).obj (Under.mk (𝟙 d'')))) ≫
        eqToHom (congrArg G.functor.obj hx) ≫ αg ≫ βe
      = G.functor.map (fromId ((Under.map (f ≫ g)).obj (Under.mk (𝟙 d''))) ≫ eqToHom hx) ≫
          αg ≫ βe := by
        rw [Functor.map_comp, eqToHom_map, Category.assoc]
    _ = G.functor.map (fromId ((Under.map f).obj (Under.mk (𝟙 d')))) ≫
          (G.functor.map ((Under.map f).map (fromId ((Under.map g).obj (Under.mk (𝟙 d''))))) ≫
            αg) ≫ βe := by
        rw [hk, Functor.map_comp, Category.assoc, Category.assoc]
    _ = (G.functor.map (fromId ((Under.map f).obj (Under.mk (𝟙 d')))) ≫ αe) ≫
          G'.functor.map (fromId ((Under.map g).obj (Under.mk (𝟙 d'')))) ≫ βe := by
        rw [hnat, Category.assoc, Category.assoc]

end UnderSection

/-- The sections over undercategories as a strict functor to categories
(HTT §2.1.1, after Example 2.1.1.2). -/
@[expose] def underSectionFunctor (F : C ⥤ D) : D ⥤ Cat.{max u v, max u v} where
  obj d := Cat.of (UnderSection F d)
  map f := (UnderSection.pullback f).toCatHom
  map_id d := by
    rw [UnderSection.pullback_id]
    rfl
  map_comp f g := by
    rw [UnderSection.pullback_comp]
    rfl

/-- The sections over undercategories of a category cofibered in groupoids as a strict
functor to groupoids (HTT §2.1.1, after Example 2.1.1.2). -/
@[expose] noncomputable def underSectionGroupoids (hF : CofiberedInGroupoids F) :
    D ⥤ Grpd.{max u v, max u v} where
  obj d := @Grpd.of (UnderSection F d)
    (@Groupoid.ofIsGroupoid (UnderSection F d) _ (UnderSection.isGroupoid hF d))
  map f := UnderSection.pullback f
  map_id d := UnderSection.pullback_id d
  map_comp f g := UnderSection.pullback_comp f g

/-- The groupoid-valued functor has the category-valued functor as its underlying functor. -/
theorem underSectionGroupoids_comp_forgetToCat (hF : CofiberedInGroupoids F) :
    underSectionGroupoids hF ⋙ Grpd.forgetToCat = underSectionFunctor F :=
  rfl

/-! ### Comparison with the Grothendieck construction -/

/-- The comparison from the Grothendieck construction of the sections over undercategories
to the total category: a section over the undercategory of `d` is sent to its value at the
identity of `d`. -/
@[expose] def underSectionComparison (F : C ⥤ D) :
    Grothendieck (underSectionFunctor F) ⥤ C where
  obj X := (X.fiber : UnderSection F X.base).functor.obj (Under.mk (𝟙 X.base))
  map {X Y} m :=
    (X.fiber : UnderSection F X.base).functor.map
        (UnderSection.fromId ((Under.map m.base).obj (Under.mk (𝟙 Y.base)))) ≫
      (m.fiber : (UnderSection.pullback m.base).obj X.fiber ⟶ Y.fiber).1.app
        (Under.mk (𝟙 Y.base))
  map_id X := by
    rw [Grothendieck.id_fiber]
    exact UnderSection.map_fromId_comp_eqToHom_app (X.fiber : UnderSection F X.base) _
  map_comp {X Y Z} m n := by
    rw [Grothendieck.comp_fiber]
    exact UnderSection.map_fromId_comp_app m.base n.base (X.fiber : UnderSection F X.base)
      (m.fiber : (UnderSection.pullback m.base).obj X.fiber ⟶ Y.fiber)
      (n.fiber : (UnderSection.pullback n.base).obj Y.fiber ⟶ Z.fiber) _

/-- The comparison functor sends an arrow of the Grothendieck construction to an arrow
lying over its base component. -/
theorem underSectionComparison_isHomLift {X Y : Grothendieck (underSectionFunctor F)}
    (m : X ⟶ Y) : F.IsHomLift m.base ((underSectionComparison F).map m) := by
  exact isHomLift_comp_of_id m.base _ _
    (UnderSection.isHomLift_transport m.base (X.fiber : UnderSection F X.base))
    ((m.fiber : (UnderSection.pullback m.base).obj X.fiber ⟶ Y.fiber).2 (Under.mk (𝟙 Y.base)))

/-- The comparison functor commutes strictly with the projections to the base. -/
theorem underSectionComparison_comp (F : C ⥤ D) :
    underSectionComparison F ⋙ F = Grothendieck.forget (underSectionFunctor F) := by
  refine CategoryTheory.Functor.ext
    (fun X ↦ (X.fiber : UnderSection F X.base).obj_eq (Under.mk (𝟙 X.base))) fun X Y m ↦ ?_
  have := underSectionComparison_isHomLift m
  exact IsHomLift.fac' F m.base ((underSectionComparison F).map m)

theorem underSectionComparison_faithful (hF : CofiberedInGroupoids F) :
    (underSectionComparison F).Faithful where
  map_injective {X Y} m n h := by
    have hm := underSectionComparison_isHomLift m
    have hn := underSectionComparison_isHomLift n
    have hn' : F.IsHomLift n.base ((underSectionComparison F).map m) := h ▸ hn
    have hb : m.base = n.base :=
      (IsHomLift.fac F m.base ((underSectionComparison F).map m)).trans
        (IsHomLift.fac F n.base ((underSectionComparison F).map m)).symm
    obtain ⟨mb, mf⟩ := m
    obtain ⟨nb, nf⟩ := n
    change mb = nb at hb
    subst hb
    suffices hfib : mf = nf by rw [hfib]
    have := UnderSection.eval_faithful hF Y.base
    apply (UnderSection.eval F Y.base).map_injective
    apply Subtype.ext
    exact hF.hom_ext mb ((X.fiber : UnderSection F X.base).functor.map
        (UnderSection.fromId ((Under.map mb).obj (Under.mk (𝟙 Y.base))))) (𝟙 Y.base)
      (UnderSection.isHomLift_transport mb (X.fiber : UnderSection F X.base))
      ((mf : (UnderSection.pullback mb).obj X.fiber ⟶ Y.fiber).2 (Under.mk (𝟙 Y.base)))
      ((nf : (UnderSection.pullback mb).obj X.fiber ⟶ Y.fiber).2 (Under.mk (𝟙 Y.base))) h

theorem underSectionComparison_full (hF : CofiberedInGroupoids F) :
    (underSectionComparison F).Full where
  map_surjective {X Y} t := by
    let GX : UnderSection F X.base := X.fiber
    let GY : UnderSection F Y.base := Y.fiber
    let t' : GX.functor.obj (Under.mk (𝟙 X.base)) ⟶ GY.functor.obj (Under.mk (𝟙 Y.base)) :=
      t
    let b : X.base ⟶ Y.base :=
      eqToHom (GX.obj_eq (Under.mk (𝟙 X.base))).symm ≫ F.map t' ≫
        eqToHom (GY.obj_eq (Under.mk (𝟙 Y.base)))
    have ht : F.IsHomLift b t' := IsHomLift.of_fac F b t' (GX.obj_eq (Under.mk (𝟙 X.base)))
      (GY.obj_eq (Under.mk (𝟙 Y.base))) rfl
    have ht' : F.IsHomLift (b ≫ 𝟙 Y.base) t' := inferInstance
    let φ := GX.functor.map (UnderSection.fromId ((Under.map b).obj (Under.mk (𝟙 Y.base))))
    have hφ : F.IsHomLift b φ := UnderSection.isHomLift_transport b GX
    obtain ⟨a, ha, hfac⟩ := hF.exists_desc b φ (𝟙 Y.base) t' hφ ht'
    have := UnderSection.eval_full hF Y.base
    let a' : (UnderSection.eval F Y.base).obj ((UnderSection.pullback b).obj GX) ⟶
        (UnderSection.eval F Y.base).obj GY := ⟨a, ha⟩
    obtain ⟨α, hα⟩ := (UnderSection.eval F Y.base).map_surjective a'
    refine ⟨⟨b, α⟩, ?_⟩
    have hα' : α.1.app (Under.mk (𝟙 Y.base)) = a := congrArg Subtype.val hα
    change φ ≫ α.1.app (Under.mk (𝟙 Y.base)) = t'
    rw [hα', hfac]

theorem underSectionComparison_essSurj (hF : CofiberedInGroupoids F) :
    (underSectionComparison F).EssSurj where
  mem_essImage c := by
    obtain ⟨G, ⟨e⟩⟩ := (UnderSection.eval_essSurj hF (F.obj c)).mem_essImage ⟨c, rfl⟩
    exact ⟨⟨F.obj c, G⟩, ⟨Fiber.fiberInclusion.mapIso e⟩⟩

/-- Every category cofibered in groupoids over `D` is equivalent over `D` to the
Grothendieck construction of a strict functor from `D` to groupoids: the comparison
functor is an equivalence of categories (HTT §2.1.1, the converse of Example 2.1.1.2). -/
theorem underSectionComparison_isEquivalence (hF : CofiberedInGroupoids F) :
    (underSectionComparison F).IsEquivalence where
  faithful := underSectionComparison_faithful hF
  full := underSectionComparison_full hF
  essSurj := underSectionComparison_essSurj hF

/-! ### Fibers of a Grothendieck construction -/

section GrothendieckFiber

variable {E : Type w₁} [Category.{w₂} E] (P : E ⥤ Cat.{v, u}) (e : E)

/-- The inclusion of a value of a diagram of categories into the Grothendieck construction
lies over a single object of the base. -/
theorem grothendieck_ι_comp_forget :
    Grothendieck.ι P e ⋙ Grothendieck.forget P = (Functor.const (P.obj e)).obj e :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    change 𝟙 e = 𝟙 e ≫ 𝟙 e ≫ 𝟙 e
    simp

/-- The value of a diagram of categories at `e` maps to the strict fiber over `e` of the
projection of its Grothendieck construction. -/
@[expose] def grothendieckFiberFunctor : P.obj e ⥤ (Grothendieck.forget P).Fiber e :=
  Fiber.inducedFunctor (grothendieck_ι_comp_forget P e)

/-- The value `χ(e)` is recovered as the fiber over `e` of the Grothendieck construction
(HTT §2.1.1, before Definition 2.1.1.1): the functor to the strict fiber is an equivalence
of categories. -/
theorem grothendieckFiberFunctor_isEquivalence :
    (grothendieckFiberFunctor P e).IsEquivalence where
  faithful :=
    { map_injective := fun {a b} f g h ↦
        (Grothendieck.ι P e).map_injective (congrArg Subtype.val h) }
  full :=
    { map_surjective := fun {a b} t ↦ by
        have ht : (Grothendieck.forget P).IsHomLift (𝟙 e) t.1 := t.2
        have hb : 𝟙 e = (Grothendieck.forget P).map t.1 :=
          (IsHomLift.fac (Grothendieck.forget P) (𝟙 e) t.1).trans (by
            change 𝟙 e ≫ (Grothendieck.forget P).map t.1 ≫ 𝟙 e = _
            exact (Category.id_comp _).trans (Category.comp_id _))
        obtain ⟨⟨β, φ⟩, ht⟩ := t
        change 𝟙 e = β at hb
        subst hb
        have ha : a = (P.map (𝟙 e)).toFunctor.obj a := by
          rw [P.map_id]
          rfl
        obtain ⟨φ', hφ'⟩ : ∃ φ' : (P.map (𝟙 e)).toFunctor.obj a ⟶ b, φ' = φ := ⟨φ, rfl⟩
        refine ⟨eqToHom ha ≫ φ', ?_⟩
        apply Subtype.ext
        change (Grothendieck.ι P e).map (eqToHom ha ≫ φ') = ⟨𝟙 e, φ⟩
        refine Grothendieck.ext _ _ rfl ?_
        rw [← hφ']
        change eqToHom
            (rfl : (P.map (𝟙 e)).toFunctor.obj a = (P.map (𝟙 e)).toFunctor.obj a) ≫
          eqToHom ha.symm ≫ eqToHom ha ≫ φ' = φ'
        simp }
  essSurj :=
    { mem_essImage := fun c ↦ by
        obtain ⟨⟨e', a⟩, h⟩ := c
        change e' = e at h
        subst h
        exact ⟨a, ⟨Iso.refl _⟩⟩ }

end GrothendieckFiber

end HigherToposTheory
