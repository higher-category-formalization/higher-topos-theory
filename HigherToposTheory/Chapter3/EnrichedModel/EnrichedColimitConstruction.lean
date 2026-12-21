module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedColimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.FilteredRepresentatives

namespace HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ EnrichedCat.{w,u,w} V)
  [HasColimitsOfSize.{w,w} V]

abbrev singleton (x : Obj F) : PUnit.{w + 1} → Obj F := fun _ ↦ x

def stageId {x : Obj F} (p : Index (objDiagram F) (singleton F x)) :
    𝟙_ V ⟶ hom F x x :=
  eId V (vertex F p PUnit.unit) ≫ (tupleHomCocone F (singleton F x) PUnit.unit PUnit.unit).ι.app p

omit [HasColimitsOfSize.{w,w} V] in
private theorem id_transport {C : EnrichedCat.{w,u,w} V} {a b : C} (h : a = b) :
    eId V a ≫ eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) h h) = eId V b := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
omit [IsFiltered J] in
theorem stageId_map {x : Obj F} {p q : Index (objDiagram F) (singleton F x)} (f : p ⟶ q) :
    stageId F p = stageId F q := by
  let t := PUnit.unit
  let c := tupleHomCocone F (singleton F x) t t
  have he : (F.map f.hom).obj (vertex F p t) = vertex F q t :=
    congrArg (fun a : (tupleFiber (objDiagram F) (singleton F x)).obj q.obj ↦ a.val t) f.map_val
  change eId V (vertex F p t) ≫ c.ι.app p = eId V (vertex F q t) ≫ c.ι.app q
  rw [← c.w f, ← Category.assoc]
  congr 1
  change eId V (vertex F p t) ≫ (F.map f.hom).map _ _ ≫ eqToHom _ = _
  rw [← Category.assoc, EnrichedFunctor.map_id]
  exact id_transport he

def ident (x : Obj F) : 𝟙_ V ⟶ hom F x x :=
  stageId F (x := x) IsFiltered.nonempty.some

theorem ident_eq (j : J) (a : F.obj j) :
    ident F (objι F j a) = eId V a ≫ homι F j a a rfl rfl := by
  let p : Index (objDiagram F) (singleton F (objι F j a)) :=
    rep j (fun _ ↦ a) (fun _ ↦ rfl)
  let q : Index (objDiagram F) (singleton F (objι F j a)) := IsFiltered.nonempty.some
  obtain ⟨r, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs q p
  exact (stageId_map F f).trans (stageId_map F g).symm

section Composition

variable {I : Type w} (x : I → Obj F) (a b c : I)

omit [HasColimitsOfSize.{w,w} V] in
private theorem comp_transport {C : EnrichedCat.{w,u,w} V} {a a' b b' c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp V a b c ≫ eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ha hc) =
      (eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ha hb) ⊗ₘ
        eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) hb hc)) ≫ eComp V a' b' c' := by
  subst a' b' c'
  simp

set_option backward.isDefEq.respectTransparency false in
def compToCocone : Cocone (homStages F x a b ⊗ homStages F x b c) where
  pt := hom F (x a) (x c)
  ι.app p := eComp V (vertex F p a) (vertex F p b) (vertex F p c) ≫
    (tupleHomCocone F x a c).ι.app p
  ι.naturality p q f := by
    let G := F.map f.hom
    have eqAt (t : I) : G.obj (vertex F p t) = vertex F q t :=
      congrArg (fun v : (tupleFiber (objDiagram F) x).obj q.obj ↦ v.val t) f.map_val
    let d := tupleHomCocone F x a c
    change (((homStages F x a b).map f) ⊗ₘ ((homStages F x b c).map f)) ≫
      eComp V (vertex F q a) (vertex F q b) (vertex F q c) ≫ d.ι.app q =
      (eComp V (vertex F p a) (vertex F p b) (vertex F p c) ≫ d.ι.app p) ≫ 𝟙 _
    rw [Category.comp_id, ← d.w f]
    change ((G.map _ _ ≫ eqToHom _) ⊗ₘ (G.map _ _ ≫ eqToHom _)) ≫ _ =
      eComp V _ _ _ ≫ (G.map _ _ ≫ eqToHom _) ≫ _
    rw [← tensorHom_comp_tensorHom_assoc]
    slice_lhs 2 3 => rw [← comp_transport (eqAt a) (eqAt b) (eqAt c)]
    simp only [Category.assoc, EnrichedFunctor.map_comp_assoc]

variable [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

def tensorHomIsColimit [Finite I] :
    IsColimit ((tupleHomCocone F x a b).tensor (tupleHomCocone F x b c)) := by
  letI : IsSifted (Index (objDiagram F) x) := IsFiltered.isSifted
  exact (tupleHomIsColimit F x a b).tensor (tupleHomIsColimit F x b c)

def triple {A : Type*} (a b c : A) (t : ULift.{w} (Fin 3)) : A := ![a,b,c] t.down

def compose (x y z : Obj F) : (hom F x y ⊗ hom F y z) ⟶ hom F x z :=
  (tensorHomIsColimit F (triple x y z) ⟨0⟩ ⟨1⟩ ⟨2⟩).desc
    (compToCocone F (triple x y z) ⟨0⟩ ⟨1⟩ ⟨2⟩)

theorem compose_ι {x y z : Obj F} (j : J) (a b c : F.obj j)
    (ha : objι F j a = x) (hb : objι F j b = y) (hc : objι F j c = z) :
    (homι F j a b ha hb ⊗ₘ homι F j b c hb hc) ≫ compose F x y z =
      eComp V a b c ≫ homι F j a c ha hc := by
  let p : Index (objDiagram F) (triple x y z) :=
    rep j (triple a b c) (fun ⟨t⟩ ↦ by fin_cases t <;> assumption)
  exact (tensorHomIsColimit F (triple x y z) ⟨0⟩ ⟨1⟩ ⟨2⟩).fac _ p

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem ident_ι {x : Obj F} (j : J) (a : F.obj j) (ha : objι F j a = x) :
    ident F x = eId V a ≫ homι F j a a ha ha := by
  subst x
  exact ident_eq F j a

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
theorem hom_hom_ext {x y : Obj F} {T : V} {f g : hom F x y ⟶ T}
    (h : ∀ (j : J) (a b : F.obj j) (ha : objι F j a = x) (hb : objι F j b = y),
      homι F j a b ha hb ≫ f = homι F j a b ha hb ≫ g) : f = g := by
  apply (tupleHomIsColimit F (pair x y) ⟨false⟩ ⟨true⟩).hom_ext
  intro p
  exact h p.obj (vertex F p ⟨false⟩) (vertex F p ⟨true⟩) (p.val.property _) (p.val.property _)

theorem homTensor_hom_ext {x y z : Obj F} {T : V}
    {f g : (hom F x y ⊗ hom F y z) ⟶ T}
    (h : ∀ (j : J) (a b c : F.obj j)
      (ha : objι F j a = x) (hb : objι F j b = y) (hc : objι F j c = z),
      (homι F j a b ha hb ⊗ₘ homι F j b c hb hc) ≫ f =
        (homι F j a b ha hb ⊗ₘ homι F j b c hb hc) ≫ g) : f = g := by
  apply (tensorHomIsColimit F (triple x y z) ⟨0⟩ ⟨1⟩ ⟨2⟩).hom_ext
  intro p
  exact h p.obj (vertex F p ⟨0⟩) (vertex F p ⟨1⟩) (vertex F p ⟨2⟩)
    (p.val.property ⟨0⟩) (p.val.property ⟨1⟩) (p.val.property ⟨2⟩)

private theorem homTensorTriple_hom_ext {v x y z : Obj F} {T : V}
    {f g : (hom F v x ⊗ (hom F x y ⊗ hom F y z)) ⟶ T}
    (h : ∀ (j : J) (a b c d : F.obj j)
      (ha : objι F j a = v) (hb : objι F j b = x) (hc : objι F j c = y) (hd : objι F j d = z),
      (homι F j a b ha hb ⊗ₘ (homι F j b c hb hc ⊗ₘ homι F j c d hc hd)) ≫ f =
        (homι F j a b ha hb ⊗ₘ (homι F j b c hb hc ⊗ₘ homι F j c d hc hd)) ≫ g) : f = g := by
  let t (i : ULift.{w} (Fin 4)) : Obj F := ![v,x,y,z] i.down
  let : IsSifted (Index (objDiagram F) t) := IsFiltered.isSifted
  apply ((tupleHomIsColimit F t ⟨0⟩ ⟨1⟩).tensor (tensorHomIsColimit F t ⟨1⟩ ⟨2⟩ ⟨3⟩)).hom_ext
  intro p
  exact h p.obj (vertex F p ⟨0⟩) (vertex F p ⟨1⟩) (vertex F p ⟨2⟩) (vertex F p ⟨3⟩)
    (p.val.property ⟨0⟩) (p.val.property ⟨1⟩) (p.val.property ⟨2⟩) (p.val.property ⟨3⟩)

set_option backward.isDefEq.respectTransparency false in
theorem ident_compose (x y : Obj F) :
    (λ_ (hom F x y)).inv ≫ ident F x ▷ _ ≫ compose F x x y = 𝟙 _ := by
  apply hom_hom_ext F
  intro j a b ha hb
  let f := homι F j a b ha hb
  let i := homι F j a a ha ha
  change f ≫ _ = f ≫ _
  rw [Category.comp_id, leftUnitor_inv_naturality_assoc, ident_ι F j a ha]
  have h : (𝟙_ V ◁ f) ≫ (eId V a ≫ i) ▷ hom F x y =
      (eId V a ▷ (a ⟶[V] b)) ≫ (i ⊗ₘ f) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [reassoc_of% h]
  slice_lhs 3 4 => erw [compose_ι F j a a b ha ha hb]
  exact e_id_comp_assoc V a b f

set_option backward.isDefEq.respectTransparency false in
theorem compose_ident (x y : Obj F) :
    (ρ_ (hom F x y)).inv ≫ _ ◁ ident F y ≫ compose F x y y = 𝟙 _ := by
  apply hom_hom_ext F
  intro j a b ha hb
  let f := homι F j a b ha hb
  let i := homι F j b b hb hb
  change f ≫ _ = f ≫ _
  rw [Category.comp_id, rightUnitor_inv_naturality_assoc, ident_ι F j b hb]
  have h : (f ▷ 𝟙_ V) ≫ hom F x y ◁ (eId V b ≫ i) =
      ((a ⟶[V] b) ◁ eId V b) ≫ (f ⊗ₘ i) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [reassoc_of% h]
  slice_lhs 3 4 => erw [compose_ι F j a b b ha hb hb]
  exact e_comp_id_assoc V a b f

set_option backward.isDefEq.respectTransparency false in
theorem compose_assoc (v x y z : Obj F) :
    (α_ (hom F v x) (hom F x y) (hom F y z)).inv ≫
      compose F v x y ▷ _ ≫ compose F v y z =
      _ ◁ compose F x y z ≫ compose F v x z := by
  apply homTensorTriple_hom_ext F
  intro j a b c d ha hb hc hd
  let p := homι F j a b ha hb
  let q := homι F j b c hb hc
  let r := homι F j c d hc hd
  let pq := homι F j a c ha hc
  let qr := homι F j b d hb hd
  change (p ⊗ₘ (q ⊗ₘ r)) ≫ _ = (p ⊗ₘ (q ⊗ₘ r)) ≫ _
  have hL : (eComp V a b c ≫ pq) ⊗ₘ r =
      (eComp V a b c ▷ (c ⟶[V] d)) ≫ (pq ⊗ₘ r) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hR : p ⊗ₘ (eComp V b c d ≫ qr) =
      ((a ⟶[V] b) ◁ eComp V b c d) ≫ (p ⊗ₘ qr) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  erw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    compose_ι F j a b c ha hb hc, tensorHom_comp_whiskerLeft_assoc,
    compose_ι F j b c d hb hc hd, hL, hR, Category.assoc, Category.assoc,
    compose_ι F j a c d ha hc hd, compose_ι F j a b d ha hb hd]
  exact e_assoc_assoc V a b c d _

/-- The ordinary enriched category on the actual colimit of object sets
and the actual colimits of representative hom diagrams. -/
def enrichedColimit : EnrichedCat.{w,u,w} V :=
  @EnrichedCat.of V _ _ (Obj F)
    { Hom := hom F
      id := ident F
      comp := compose F
      id_comp := ident_compose F
      comp_id := compose_ident F
      assoc := compose_assoc F }

def stageLeg (j : J) : F.obj j ⟶ enrichedColimit F where
  obj := objι F j
  map a b := homι F j a b rfl rfl
  map_id a := (ident_eq F j a).symm
  map_comp a b c := (compose_ι F j a b c rfl rfl rfl).symm

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
omit [IsFiltered J] in
theorem homι_transport {j : J} {x y x' y' : Obj F} {a b : F.obj j}
    (ha : objι F j a = x) (hb : objι F j b = y) (ex : x = x') (ey : y = y') :
    homι F j a b ha hb ≫ eqToHom (congrArg₂ (hom F) ex ey) =
      homι F j a b (ha.trans ex) (hb.trans ey) := by
  cases ex
  cases ey
  exact Category.comp_id _

omit [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] in
omit [IsFiltered J] in
theorem homι_map {j k : J} (f : j ⟶ k) (a b : F.obj j) {x y : Obj F}
    (ha : objι F j a = x) (hb : objι F j b = y) :
    (F.map f).map a b ≫ homι F k ((F.map f).obj a) ((F.map f).obj b)
      ((leg_map (objDiagram F) f a).trans ha) ((leg_map (objDiagram F) f b).trans hb) =
    homι F j a b ha hb := by
  let p := pairRep F j a b ha hb
  let q := pairRep F k ((F.map f).obj a) ((F.map f).obj b)
    ((leg_map (objDiagram F) f a).trans ha) ((leg_map (objDiagram F) f b).trans hb)
  let r : p ⟶ q := homMk f (fun t ↦ by rcases t with ⟨_ | _⟩ <;> rfl)
  have h := colimit.w (homStages F (pair x y) ⟨false⟩ ⟨true⟩) r
  change ((F.map f).map a b ≫ 𝟙 _) ≫ homι F k _ _ _ _ = homι F j a b ha hb at h
  rwa [Category.comp_id] at h

set_option backward.isDefEq.respectTransparency false in
def enrichedCocone : Cocone F where
  pt := enrichedColimit F
  ι.app := stageLeg F
  ι.naturality j k f := by
    refine EnrichedFunctor.ext V (leg_map (objDiagram F) f) ?_
    intro a b
    change ((F.map f).map a b ≫ homι F k ((F.map f).obj a) ((F.map f).obj b) rfl rfl) ≫
      eqToHom _ = homι F j a b rfl rfl ≫ 𝟙 _
    calc
      _ = (F.map f).map a b ≫ homι F k ((F.map f).obj a) ((F.map f).obj b)
          (leg_map (objDiagram F) f a) (leg_map (objDiagram F) f b) :=
        (Category.assoc _ _ _).trans (congrArg ((F.map f).map a b ≫ ·)
          (homι_transport F rfl rfl (leg_map (objDiagram F) f a) (leg_map (objDiagram F) f b)))
      _ = _ := (homι_map F f a b rfl rfl).trans (Category.comp_id _).symm

end Composition

end

end HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
