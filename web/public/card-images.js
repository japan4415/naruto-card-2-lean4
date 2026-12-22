// Trusted presentation data only. A peer supplies a visible card number, never a URL.
// Fragments select original drawings from the playmat design. No card ID is sent.
const art = name => "./landscapes.svg#" + name
const catalog = new Map([
  ["N-001",art("dawn")],   ["N-002",art("wind")],   ["N-003",art("moon")],
  ["N-004",art("sky")],    ["N-005",art("dawn")],   ["N-006",art("mist")],
  ["N-007",art("bolt")],   ["N-008",art("moon")],   ["N-009",art("sky")],
  ["N-010",art("wind")],   ["N-012",art("bolt")],   ["N-013",art("moon")],
  ["N-014",art("bolt")],   ["N-015",art("sky")],    ["N-016",art("wind")],
  ["N-017",art("mist")],   ["N-018",art("dawn")],   ["N-019",art("dawn")],
  ["N-020",art("moon")],   ["N-021",art("sky")],    ["N-022",art("mist")],
  ["SP-001",art("wind")],
])

export function imageURL(number) {
  return catalog.get(number)
}

// Build the narrow img-src list from the same catalog used by the browser.
export function imageSources(urls=catalog.values()) {
  const sources=new Set(["'self'", "data:"])
  for (const value of urls) {
    if (/^\.\/landscapes\.svg#[a-z]+$/.test(value)) continue
    const url=new URL(value)
    if (url.protocol!=="https:" || url.username || url.password || !/^[a-z0-9.-]+$/.test(url.hostname))
      throw Error("Invalid card image origin")
    sources.add(url.origin)
  }
  return [...sources].join(" ")
}
